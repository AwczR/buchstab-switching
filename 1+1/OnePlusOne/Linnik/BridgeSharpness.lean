import Std

/-!
# Sharpness of the binary Goldbach bridge (`OnePlusOne.Linnik.BridgeSharpness`)

`binary_goldbach_bridge_of_K` (in `OnePlusOne.Linnik.Reduction`) moves an even `N` back into the
finitely verified range `[4, 4 * 10^18]` by subtracting a sum of at most `K` powers of two. It
covers `N ≤ linnikBridgeOf K = (2^(K+1) - 2) * 2^61 + 4 * 10^18 = (2^K - 1) * 2^62 + 4 * 10^18`.

This file shows that the ceiling is sharp for that method: for every `n` with
`linnikBridgeOf K < n ≤ (2^K - 1) * 2^62 + 2^62 + 2`, no sum of at most `K` powers of two
(exponent `0` allowed) leaves a remainder in `[4, 4 * 10^18]`. The offset would have to be
`(2^K - 1) * 2^62 + d` with `0 < d < 2^62`, whose binary weight is at least `K + 1`, while a sum of
`k` powers of two has binary weight at most `k`. The statement only limits reductions to this
finite range; it says nothing about Goldbach representations themselves.

The argument and the Lean proof are due to `Kiaelen-sub`
(https://github.com/Visio-Vanitas/buchstab-switching/issues/16); here it is checked on
Lean v4.36.0 and specialized to the bridge ceilings used in this repository. The file depends only
on `Std`. The constants below are the literal bodies of `linnikBridge12` and `linnikBridge18`.
-/

namespace OnePlusOne.Linnik.BridgeSharpness


/-- The number of ones in the binary expansion. -/
def binaryWeight (n : Nat) : Nat :=
  if n = 0 then 0 else binaryWeight (n / 2) + n % 2
termination_by n
decreasing_by omega

private theorem weight_zero : binaryWeight 0 = 0 := by
  rw [binaryWeight]
  rfl

private theorem weight_step (n : Nat) :
    binaryWeight n = binaryWeight (n / 2) + n % 2 := by
  by_cases hn : n = 0
  · subst n
    simp [weight_zero]
  · calc
      binaryWeight n = (if n = 0 then 0 else binaryWeight (n / 2) + n % 2) :=
        binaryWeight.eq_1 n
      _ = _ := by simp [hn]

private theorem weight_pos {n : Nat} (hn : 0 < n) : 0 < binaryWeight n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [weight_step]
    by_cases h : 0 < n / 2
    · have hw := ih (n / 2) (by omega) h
      omega
    · omega

private theorem weight_succ_le (n : Nat) :
    binaryWeight (n + 1) ≤ binaryWeight n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [weight_step (n + 1), weight_step n]
    by_cases h : n % 2 = 0
    · have hdiv : (n + 1) / 2 = n / 2 := by omega
      rw [hdiv]
      omega
    · have hd : (n + 1) / 2 = n / 2 + 1 := by omega
      have hn : n / 2 < n := by omega
      rw [hd]
      have hw := ih (n / 2) hn
      omega

private theorem weight_add_pow_le (n k : Nat) :
    binaryWeight (n + 2 ^ k) ≤ binaryWeight n + 1 := by
  induction k generalizing n with
  | zero => simpa using weight_succ_le n
  | succ k ih =>
    rw [Nat.pow_succ, weight_step (n + 2 ^ k * 2), weight_step n]
    have hdiv : (n + 2 ^ k * 2) / 2 = n / 2 + 2 ^ k := by omega
    have hmod : (n + 2 ^ k * 2) % 2 = n % 2 := by omega
    rw [hdiv, hmod]
    have hw := ih (n / 2)
    omega

private theorem weight_pow_sum_le (ks : List Nat) :
    binaryWeight ((ks.map (fun k => 2 ^ k)).sum) ≤ ks.length := by
  induction ks with
  | nil => simp [weight_zero]
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.add_comm (2 ^ k)]
    have hw := weight_add_pow_le ((ks.map (fun k => 2 ^ k)).sum) k
    omega

private theorem weight_mul_pow_add (m : Nat) {d k : Nat} (hd : d < 2 ^ k) :
    binaryWeight (m * 2 ^ k + d) = binaryWeight m + binaryWeight d := by
  induction k generalizing d with
  | zero =>
    have hd0 : d = 0 := by simpa using hd
    simp [hd0, weight_zero]
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at *
    rw [weight_step (m * 2 ^ k * 2 + d), weight_step d]
    have hdiv : (m * 2 ^ k * 2 + d) / 2 = m * 2 ^ k + d / 2 := by omega
    have hmod : (m * 2 ^ k * 2 + d) % 2 = d % 2 := by omega
    rw [hdiv, hmod, ih (by omega)]
    omega

/-- A nonzero low part needs at least one more power than the high part's bit count. -/
theorem noOffsetInsideFullBinaryBlock (m d k : Nat) (ks : List Nat)
    (hLen : ks.length ≤ binaryWeight m) (hdPos : 0 < d) (hd : d < 2 ^ k) :
    (ks.map (fun e => 2 ^ e)).sum ≠ m * 2 ^ k + d := by
  intro hSum
  have hw := weight_pow_sum_le ks
  rw [hSum, weight_mul_pow_add m hd] at hw
  have hdWeight := weight_pos hdPos
  omega

private theorem weight_all_ones (k : Nat) : binaryWeight (2 ^ k - 1) = k := by
  induction k with
  | zero => exact weight_zero
  | succ k ih =>
    have hpos : 0 < (2 : Nat) ^ k := Nat.two_pow_pos k
    rw [Nat.pow_succ, weight_step]
    have hdiv : (2 ^ k * 2 - 1) / 2 = 2 ^ k - 1 := by omega
    have hmod : (2 ^ k * 2 - 1) % 2 = 1 := by omega
    rw [hdiv, hmod, ih]

/-- Just beyond the consecutive coverage from a fully populated high block,
    every target in this interval requires more than `k` powers to reach the base. -/
theorem binaryBridgeGap (k e cap n : Nat) (ks : List Nat) (r : Nat)
    (hLen : ks.length ≤ k) (hrLo : 4 ≤ r) (hrHi : r ≤ cap)
    (hnLo : (2 ^ k - 1) * 2 ^ e + cap < n)
    (hnHi : n ≤ (2 ^ k - 1) * 2 ^ e + 2 ^ e + 2) :
    (ks.map (fun exponent => 2 ^ exponent)).sum + r ≠ n := by
  intro hEq
  let d := n - ((2 ^ k - 1) * 2 ^ e) - r
  have hdPos : 0 < d := by dsimp [d]; omega
  have hd : d < 2 ^ e := by dsimp [d]; omega
  have hSum : (ks.map (fun exponent => 2 ^ exponent)).sum = (2 ^ k - 1) * 2 ^ e + d := by
    dsimp [d]
    omega
  have hLen' : ks.length ≤ binaryWeight (2 ^ k - 1) := by rwa [weight_all_ones]
  exact noOffsetInsideFullBinaryBlock (2 ^ k - 1) d e ks hLen' hdPos hd hSum

/-- Sharpness of the v3 (`K = 12`) bridge ceiling `linnikBridge12`. -/
theorem no_base_reduction_beyond_bridge12 (ks : List Nat) (r n : Nat)
    (hLen : ks.length ≤ 12) (hrLo : 4 ≤ r) (hrHi : r ≤ 4 * 10 ^ 18)
    (hnLo : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < n)
    (hnHi : n ≤ (2 ^ 12 - 1) * 2 ^ 62 + 2 ^ 62 + 2) :
    (ks.map (fun e => 2 ^ e)).sum + r ≠ n := by
  have h : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 = (2 ^ 12 - 1) * 2 ^ 62 + 4 * 10 ^ 18 := by decide
  exact binaryBridgeGap 12 62 (4 * 10 ^ 18) n ks r hLen hrLo hrHi (h ▸ hnLo) hnHi

/-- Sharpness of the v2 (`K = 18`) bridge ceiling `linnikBridge18`. -/
theorem no_base_reduction_beyond_bridge18 (ks : List Nat) (r n : Nat)
    (hLen : ks.length ≤ 18) (hrLo : 4 ≤ r) (hrHi : r ≤ 4 * 10 ^ 18)
    (hnLo : (2 ^ 19 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < n)
    (hnHi : n ≤ (2 ^ 18 - 1) * 2 ^ 62 + 2 ^ 62 + 2) :
    (ks.map (fun e => 2 ^ e)).sum + r ≠ n := by
  have h : (2 ^ 19 - 2) * 2 ^ 61 + 4 * 10 ^ 18 = (2 ^ 18 - 1) * 2 ^ 62 + 4 * 10 ^ 18 := by decide
  exact binaryBridgeGap 18 62 (4 * 10 ^ 18) n ks r hLen hrLo hrHi (h ▸ hnLo) hnHi

/-- The first even integer after `linnikBridge12` cannot be reduced to `[4, 4 * 10^18]` with at most
12 powers of two. -/
theorem first_even_after_bridge12 (ks : List Nat) (r : Nat)
    (hLen : ks.length ≤ 12) (hrLo : 4 ≤ r) (hrHi : r ≤ 4 * 10 ^ 18) :
    (ks.map (fun e => 2 ^ e)).sum + r ≠ (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 + 2 :=
  no_base_reduction_beyond_bridge12 ks r _ hLen hrLo hrHi (by decide) (by decide)

end OnePlusOne.Linnik.BridgeSharpness
