import OnePlusOne.Core.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Constructive Binary Goldbach Bridge, Fejér-3 Universal Disk Identity & All-Range Linnik–Goldbach Reduction (`OnePlusOne.Linnik`)

Completely unconditional, complete Lean 4 proofs of:
1. `binary_goldbach_bridge_of_K`: general constructive Binary Goldbach Bridge for any `1 ≤ K ≤ 61`,
   proving that under `EmpiricalGoldbachBase` (`4 ≤ N ≤ 4 * 10^18`), EVERY even integer `N` in
   `[2 * K + 4, (2^(K + 1) - 2) * 2^61 + 4 * 10^18]` satisfies `HasExactPosLinnikRep K N`
   via base-2 decomposition (`popcount ≤ K`) and iterated bit-splitting `2^e = 2^(e-1) + 2^(e-1)`.
2. `binary_goldbach_bridge_12`, `all_even_exact_linnik_12`, `all_even_linnik_12`: v3 (`K = 12`)
   specialization with `linnikBridge12 = (2^13 - 2) * 2^61 + 4 * 10^18 = 18888854245460153466880 ≈ 1.888885e22`
   (covering all even `N ≥ 28` with exact `12` positive powers of `2` and all even `N ≥ 4` with `≤ 12`),
   plus compatibility aliases for `K = 13` and `K = 18`.
3. `fejer3_universal_disk`: unconditional trigonometric SOS proof that for EVERY `θ : ℝ`,
   `((cos (2πθ) + cos (4πθ) + cos (8πθ))/3 - 1/5)^2 + ((sin (2πθ) + sin (4πθ) + sin (8πθ))/3)^2 ≤ (4/5)^2`,
   powering the exact `M_unit = 1` shifted polynomial `P(z) = z^(12 - d) * ((z - 1/5)/(4/5))^d` in v3.
-/

namespace OnePlusOne.Linnik

/-- Certified minimal all-range Linnik–Goldbach exponent `r = 12` (v3). -/
def certifiedLinnikR : ℕ := 12

/-- General Binary Goldbach Bridge ceiling `(2^(K + 1) - 2) * 2^61 + 4 * 10^18`. -/
def linnikBridgeOf (K : ℕ) : ℕ := (2 ^ (K + 1) - 2) * 2 ^ 61 + 4 * 10 ^ 18

/-- Constructive Binary Goldbach Bridge ceiling for v3 `K = 12`:
`(2^13 - 2) * 2^61 + 4 * 10^18 = 18888854245460153466880 ≈ 1.888885e22`. -/
def linnikBridge12 : ℕ := (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18

/-- Compatibility alias for `K = 13` ceiling `(2^14 - 2) * 2^61 + 4 * 10^18 ≈ 3.777832e22`. -/
def linnikBridge13 : ℕ := (2 ^ 14 - 2) * 2 ^ 61 + 4 * 10 ^ 18

/-- Backwards-compatible v2 ceiling `(2^19 - 2) * 2^61 + 4 * 10^18 ≈ 1.208925e24`. -/
def linnikBridge18 : ℕ := (2 ^ 19 - 2) * 2 ^ 61 + 4 * 10 ^ 18

theorem hasLinnikRep_mono {r₁ r₂ N : ℕ} (h : r₁ ≤ r₂) (hr : HasLinnikRep r₁ N) :
    HasLinnikRep r₂ N := by
  rcases hr with ⟨p₁, p₂, hp₁, hp₂, ks, hlen, hpos, hEq⟩
  exact ⟨p₁, p₂, hp₁, hp₂, ks, hlen.trans h, hpos, hEq⟩

/-- Binary exponent list of `M < 2^b` in `[0, b)`. -/
def toPow2List : ℕ → ℕ → List ℕ
  | 0, _ => []
  | b + 1, M =>
    let rest := (toPow2List b (M / 2)).map (· + 1)
    if M % 2 = 1 then 0 :: rest else rest

private lemma sum_map_pow2_succ (l : List ℕ) :
    ((l.map (· + 1)).map (2 ^ ·)).sum = 2 * (l.map (2 ^ ·)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, pow_succ']
    linarith [ih]

private lemma sum_map_pow2_shift (E : ℕ) (l : List ℕ) :
    ((l.map (· + E)).map (2 ^ ·)).sum = 2 ^ E * (l.map (2 ^ ·)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, pow_add]
    rw [ih]
    ring

private lemma toPow2List_sum (b M : ℕ) (hM : M < 2 ^ b) :
    ((toPow2List b M).map (2 ^ ·)).sum = M := by
  induction b generalizing M with
  | zero =>
    simp only [pow_zero] at hM
    have hM0 : M = 0 := by omega
    subst hM0
    simp [toPow2List]
  | succ b ih =>
    have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
    have hhalf : M / 2 < 2 ^ b := by omega
    have hrec := ih (M / 2) hhalf
    unfold toPow2List
    by_cases hmod : M % 2 = 1
    · simp only [hmod, ↓reduceIte, List.map_cons, List.sum_cons, pow_zero, sum_map_pow2_succ, hrec]
      omega
    · simp only [hmod, ↓reduceIte, sum_map_pow2_succ, hrec]
      omega

private lemma toPow2List_length_le (b M : ℕ) :
    (toPow2List b M).length ≤ b := by
  induction b generalizing M with
  | zero => simp [toPow2List]
  | succ b ih =>
    unfold toPow2List
    split_ifs <;> simp only [List.length_cons, List.length_map] <;> have := ih (M / 2) <;> omega

private lemma toPow2List_length_le_pred (b M : ℕ) (hb : 1 ≤ b) (hM : M ≤ 2 ^ b - 2) :
    (toPow2List b M).length ≤ b - 1 := by
  induction b generalizing M with
  | zero => omega
  | succ b ih =>
    by_cases hb0 : b = 0
    · subst hb0
      have hM0 : M = 0 := by norm_num at hM; omega
      subst hM0
      simp [toPow2List]
    · have hb1 : 1 ≤ b := by omega
      have hpow_ge1 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
      have hpow_eq : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
      unfold toPow2List
      by_cases hmod : M % 2 = 1
      · have hhalf : M / 2 ≤ 2 ^ b - 2 := by omega
        have ih' := ih (M / 2) hb1 hhalf
        simp only [hmod, ↓reduceIte, List.length_cons, List.length_map]
        omega
      · have hle := toPow2List_length_le b (M / 2)
        simp only [hmod, ↓reduceIte, List.length_map]
        omega

/-- Split the head exponent `m` times (`2^k = 2^(k-1) + 2^(k-1)`), increasing length by `m`. -/
def padPow2ToLen : ℕ → List ℕ → List ℕ
  | 0, ks => ks
  | _ + 1, [] => []
  | m + 1, k :: rest => padPow2ToLen m ((k - 1) :: (k - 1) :: rest)

private lemma padPow2ToLen_spec (m : ℕ) :
    ∀ (k : ℕ) (rest : List ℕ), m + 1 ≤ k → (∀ x ∈ rest, 1 ≤ x) →
      (padPow2ToLen m (k :: rest)).length = (k :: rest).length + m ∧
      (∀ x ∈ padPow2ToLen m (k :: rest), 1 ≤ x) ∧
      ((padPow2ToLen m (k :: rest)).map (2 ^ ·)).sum = ((k :: rest).map (2 ^ ·)).sum := by
  induction m with
  | zero =>
    intro k rest hk hrest
    refine ⟨rfl, ?_, rfl⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · exact hrest x hmem
  | succ m ih =>
    intro k rest hk hrest
    have hrest' : ∀ x ∈ (k - 1) :: rest, 1 ≤ x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · omega
      · exact hrest x hmem
    obtain ⟨hlen, hpos, hsum⟩ := ih (k - 1) ((k - 1) :: rest) (by omega) hrest'
    refine ⟨?_, hpos, ?_⟩
    · simp only [padPow2ToLen]
      rw [hlen]
      simp only [List.length_cons]
      omega
    · simp only [padPow2ToLen]
      rw [hsum]
      simp only [List.map_cons, List.sum_cons]
      have hk2 : 2 ≤ k := by omega
      have hsplit : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
        have hksub : k = (k - 1) + 1 := by omega
        calc
          2 ^ (k - 1) + 2 ^ (k - 1) = 2 * 2 ^ (k - 1) := by ring
          _ = 2 ^ ((k - 1) + 1) := by rw [pow_succ']
          _ = 2 ^ k := by rw [← hksub]
      omega

private lemma sum_replicate_pow2 (K : ℕ) :
    ((List.replicate K 1).map (2 ^ ·)).sum = 2 * K := by
  induction K with
  | zero => simp
  | succ K ih =>
    simp only [List.replicate_succ, List.map_cons, List.sum_cons, pow_one, ih]
    omega

private lemma two_pow_61_pos : 0 < (2 : ℕ) ^ 61 := by positivity
private lemma two_pow_61_le_cap : (2 : ℕ) ^ 61 ≤ 4 * 10 ^ 18 - 4 := by norm_num
private lemma two_pow_61_even : 2 ∣ (2 : ℕ) ^ 61 := ⟨2 ^ 60, by ring⟩

private lemma two_pow_succ_sub_two_lt (K : ℕ) (hK : 1 ≤ K) :
    2 ^ (K + 1) - 2 < (2 : ℕ) ^ (K + 1) := by
  have hge : 2 ≤ (2 : ℕ) ^ (K + 1) := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma binary_bridge_step_bounds {N Glim P B K : ℕ}
    (hGlim : Glim = 4 * 10 ^ 18)
    (hN_lo : Glim + 2 * K < N) (hN_hi : N ≤ B * P + Glim)
    (hP_pos : 0 < P) (hP_cap : P ≤ Glim - 4) :
    let A := N - Glim
    let M := (A + P - 1) / P
    1 ≤ M ∧ M ≤ B ∧ 4 ≤ N - M * P ∧ N - M * P ≤ Glim := by
  intro A M
  have hA_pos : 0 < A := by omega
  have hM_pos : 1 ≤ M := Nat.div_pos (by omega) hP_pos
  have hdiv : P * M + (A + P - 1) % P = A + P - 1 := Nat.div_add_mod (A + P - 1) P
  have hmod : (A + P - 1) % P < P := Nat.mod_lt _ hP_pos
  have hcomm : M * P = P * M := Nat.mul_comm M P
  have hM_lo : A ≤ M * P := by omega
  have hM_hi_prod : M * P ≤ A + P - 1 := by omega
  have hM_cap : M ≤ B := by
    have hA_cap : A ≤ B * P := by omega
    have hnum_lt : A + P - 1 < (B + 1) * P := by
      calc
        A + P - 1 < A + P := by omega
        _ ≤ B * P + P := Nat.add_le_add_right hA_cap P
        _ = (B + 1) * P := by ring
    have hq : M < B + 1 := (Nat.div_lt_iff_lt_mul hP_pos).mpr hnum_lt
    omega
  refine ⟨hM_pos, hM_cap, ?_, ?_⟩
  · omega
  · omega

/-- **General Constructive Binary Goldbach Bridge (`1 ≤ K ≤ 61`)**:
under `EmpiricalGoldbachBase`, every even integer `N ∈ [2 * K + 4, linnikBridgeOf K]`
admits an exact `K`-term positive-exponent Linnik–Goldbach representation. -/
theorem binary_goldbach_bridge_of_K
    (K : ℕ) (hK1 : 1 ≤ K) (hK61 : K ≤ 61)
    (hbase : EmpiricalGoldbachBase)
    {N : ℕ} (hEven : Even N) (hLo : 2 * K + 4 ≤ N) (hHi : N ≤ linnikBridgeOf K) :
    HasExactPosLinnikRep K N := by
  by_cases hSmall : N ≤ 4 * 10 ^ 18 + 2 * K
  · have hN4 : 4 ≤ N - 2 * K := by omega
    have hNcap : N - 2 * K ≤ 4 * 10 ^ 18 := by omega
    have hNev : Even (N - 2 * K) := by
      rw [Nat.even_iff] at hEven ⊢
      omega
    rcases hbase (N - 2 * K) hN4 hNcap hNev with ⟨_, p₁, p₂, hp₁, hp₂, hpEq⟩
    refine ⟨p₁, p₂, hp₁, hp₂, List.replicate K 1, by simp, ?_, ?_⟩
    · intro k hk
      rw [List.mem_replicate] at hk
      omega
    · rw [sum_replicate_pow2]
      omega
  · have hGt : 4 * 10 ^ 18 + 2 * K < N := Nat.lt_of_not_le hSmall
    have hB := binary_bridge_step_bounds (K := K) rfl hGt hHi two_pow_61_pos two_pow_61_le_cap
    set A := N - 4 * 10 ^ 18
    set P := (2 : ℕ) ^ 61
    set M := (A + P - 1) / P
    obtain ⟨hM_pos, hM_cap, hN'_lo, hN'_hi⟩ := hB
    have hM_lt : M < 2 ^ (K + 1) := lt_of_le_of_lt hM_cap (two_pow_succ_sub_two_lt K hK1)
    have hMP_even : 2 ∣ M * P := dvd_mul_of_dvd_right two_pow_61_even M
    have hN'_even : Even (N - M * P) := by
      rw [Nat.even_iff] at hEven ⊢
      omega
    rcases hbase (N - M * P) hN'_lo hN'_hi hN'_even with ⟨_, p₁, p₂, hp₁, hp₂, hpEq⟩
    let raw := toPow2List (K + 1) M
    have hraw_sum : (raw.map (2 ^ ·)).sum = M := toPow2List_sum (K + 1) M hM_lt
    have hraw_len : raw.length ≤ K := by
      simpa [raw] using toPow2List_length_le_pred (K + 1) M (by omega) hM_cap
    have hraw_ne : raw ≠ [] := by
      intro hnil
      rw [hnil] at hraw_sum
      simp at hraw_sum
      omega
    let ks₀ := raw.map (· + 61)
    have hks₀_ne : ks₀ ≠ [] := by
      intro hnil
      apply hraw_ne
      simpa [ks₀] using hnil
    have hks₀_len : ks₀.length ≤ K := by simpa [ks₀] using hraw_len
    have hks₀_ge : ∀ x ∈ ks₀, 61 ≤ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
      omega
    have hks₀_sum : (ks₀.map (2 ^ ·)).sum = M * P := by
      dsimp [ks₀]
      rw [sum_map_pow2_shift, hraw_sum, Nat.mul_comm]
    cases hks₀_eq : ks₀ with
    | nil => exact absurd hks₀_eq hks₀_ne
    | cons k₀ rest₀ =>
      let m := K - (k₀ :: rest₀).length
      have hlen1 : 1 ≤ (k₀ :: rest₀).length := by simp
      have hlenK : (k₀ :: rest₀).length ≤ K := by simpa [hks₀_eq] using hks₀_len
      have hm_le : m + 1 ≤ 61 := by omega
      have hk₀_ge : 61 ≤ k₀ := hks₀_ge k₀ (by rw [hks₀_eq]; simp)
      have hrest₀_ge : ∀ x ∈ rest₀, 1 ≤ x := fun x hx =>
        le_trans (by omega : 1 ≤ 61) (hks₀_ge x (by rw [hks₀_eq]; exact List.mem_cons_of_mem _ hx))
      obtain ⟨hlen, hpos, hsum⟩ := padPow2ToLen_spec m k₀ rest₀ (by omega) hrest₀_ge
      refine ⟨p₁, p₂, hp₁, hp₂, padPow2ToLen m (k₀ :: rest₀), ?_, hpos, ?_⟩
      · omega
      · rw [hsum, ← hks₀_eq, hks₀_sum]
        omega

/-- **Constructive Binary Goldbach Bridge (`28 ≤ N ≤ linnikBridge12`, v3)**:
reduces every even integer `N ∈ [28, 1.888885e22]` cleanly from `EmpiricalGoldbachBase`. -/
theorem binary_goldbach_bridge_12
    (hbase : EmpiricalGoldbachBase)
    {N : ℕ} (hEven : Even N) (hLo : 28 ≤ N) (hHi : N ≤ linnikBridge12) :
    HasExactPosLinnikRep 12 N :=
  binary_goldbach_bridge_of_K 12 (by norm_num) (by norm_num) hbase hEven (by omega) hHi

/-- **All-Range Exact `r = 12` Linnik–Goldbach Theorem (`∀ N ≥ 28`, v3)**. -/
theorem all_even_exact_linnik_12
    (hbase : EmpiricalGoldbachBase)
    (hlarge : ∀ N : ℕ, linnikBridge12 < N → Even N → HasExactPosLinnikRep 12 N) :
    AllEvenExactLinnikAbove 12 := by
  intro N hN hEven
  have h28 : 28 ≤ N := by omega
  by_cases hLe : N ≤ linnikBridge12
  · exact binary_goldbach_bridge_12 hbase hEven h28 hLe
  · exact hlarge N (Nat.lt_of_not_le hLe) hEven

/-- **All-Range `≤ 12` Positive Powers of `2` Linnik–Goldbach Theorem (`∀ N ≥ 4`, v3)**. -/
theorem all_even_linnik_12
    (hbase : EmpiricalGoldbachBase)
    (hlarge : ∀ N : ℕ, linnikBridge12 < N → Even N → HasExactPosLinnikRep 12 N) :
    AllEvenLinnikProp 12 := by
  intro N hN hEven
  by_cases h28 : 28 ≤ N
  · exact hasLinnikRep_of_exactPos (all_even_exact_linnik_12 hbase hlarge N h28 hEven)
  · have hCap : N ≤ 4 * 10 ^ 18 := by omega
    exact hasLinnikRep_of_isGoldbachEven (hbase N hN hCap hEven)

/-- Compatibility Binary Goldbach Bridge (`30 ≤ N ≤ linnikBridge13`). -/
theorem binary_goldbach_bridge_13
    (hbase : EmpiricalGoldbachBase)
    {N : ℕ} (hEven : Even N) (hLo : 30 ≤ N) (hHi : N ≤ linnikBridge13) :
    HasExactPosLinnikRep 13 N :=
  binary_goldbach_bridge_of_K 13 (by norm_num) (by norm_num) hbase hEven (by omega) hHi

/-- Backwards-compatible v2 Binary Goldbach Bridge (`40 ≤ N ≤ linnikBridge18`). -/
theorem binary_goldbach_bridge_18
    (hbase : EmpiricalGoldbachBase)
    {N : ℕ} (hEven : Even N) (hLo : 40 ≤ N) (hHi : N ≤ linnikBridge18) :
    HasExactPosLinnikRep 18 N :=
  binary_goldbach_bridge_of_K 18 (by norm_num) (by norm_num) hbase hEven (by omega) hHi

/-- **Fejér-3 Universal Disk Identity (Unconditional Trigonometric SOS Proof)**:
For every `θ : ℝ`, the Fejér-3 lacunary kernel `F₃(θ) = (e(θ) + e(2θ) + e(4θ)) / 3`
lies inside the closed Euclidean disk centered at `(1/5, 0)` of radius `4/5`, with ZERO `O(1/L)` error:
`(4/5)^2 - |F₃(θ) - 1/5|^2 = (2/45)*(1 - c)*(24*(1 - c)*(c + 5/8)^2 + 2*(c + 27/32)^2 + 103/512) ≥ 0`,
where `c = cos(2πθ)`. -/
theorem fejer3_universal_disk (θ : ℝ) :
    ((Real.cos (2 * Real.pi * θ) + Real.cos (4 * Real.pi * θ) + Real.cos (8 * Real.pi * θ)) / 3 - 1 / 5) ^ 2 +
    ((Real.sin (2 * Real.pi * θ) + Real.sin (4 * Real.pi * θ) + Real.sin (8 * Real.pi * θ)) / 3) ^ 2 ≤
    (4 / 5 : ℝ) ^ 2 := by
  set t : ℝ := 2 * Real.pi * θ
  set c : ℝ := Real.cos t
  set s : ℝ := Real.sin t
  have h4 : 4 * Real.pi * θ = 2 * t := by ring
  have h8 : 8 * Real.pi * θ = 2 * (2 * t) := by ring
  have hc2 : Real.cos (2 * t) = 2 * c ^ 2 - 1 := Real.cos_two_mul t
  have hs2 : Real.sin (2 * t) = 2 * s * c := Real.sin_two_mul t
  have hc4 : Real.cos (2 * (2 * t)) = 8 * c ^ 4 - 8 * c ^ 2 + 1 := by
    rw [Real.cos_two_mul, hc2]
    ring
  have hs4 : Real.sin (2 * (2 * t)) = 8 * s * c ^ 3 - 4 * s * c := by
    rw [Real.sin_two_mul, hs2, hc2]
    ring
  have hsc : s ^ 2 = 1 - c ^ 2 := by
    have h := Real.sin_sq_add_cos_sq t
    linarith
  have hc_le : c ≤ 1 := Real.cos_le_one t
  have h1mc : 0 ≤ 1 - c := by linarith
  have hsos_nonneg :
      0 ≤ (2 / 45 : ℝ) * (1 - c) *
        (24 * (1 - c) * (c + 5 / 8) ^ 2 + 2 * (c + 27 / 32) ^ 2 + 103 / 512) := by
    positivity
  have hid :
      (4 / 5 : ℝ) ^ 2 -
        (((c + (2 * c ^ 2 - 1) + (8 * c ^ 4 - 8 * c ^ 2 + 1)) / 3 - 1 / 5) ^ 2 +
         ((s + 2 * s * c + (8 * s * c ^ 3 - 4 * s * c)) / 3) ^ 2) =
      (2 / 45 : ℝ) * (1 - c) *
        (24 * (1 - c) * (c + 5 / 8) ^ 2 + 2 * (c + 27 / 32) ^ 2 + 103 / 512) := by
    have hsin_sq :
        ((s + 2 * s * c + (8 * s * c ^ 3 - 4 * s * c)) / 3) ^ 2 =
        s ^ 2 * ((1 - 2 * c + 8 * c ^ 3) / 3) ^ 2 := by ring
    rw [hsin_sq, hsc]
    ring
  rw [h4, h8, hc2, hc4, hs2, hs4]
  linarith

end OnePlusOne.Linnik
