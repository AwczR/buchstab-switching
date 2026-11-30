import BuchstabSwitching.Sieve.ShiftedPrimeRemainder

/-!
# Twin Shifted-Prime Set `{p + 2}` and Exact Counting Identities

Twin analogue of `BuchstabSwitching.Core.ShiftedPrimes` / the counting section of
`BuchstabSwitching.Sieve.ShiftedPrimeRemainder.CountingAndRem`.

* `twinCoprimePrimes x` : odd primes `p ≤ x` (the primes coprime to the shift `2`; the even-N
  analogue is `shiftedCoprimePrimes N`, primes `p < N` with `¬ p ∣ N`).
  Note: `twinCoprimePrimes x` is literally `(Finset.range (x + 1)).filter (p.Prime ∧ ¬ p ∣ 2)`,
  i.e. the switching engine's `twinBasePrimes (x + 1)` (which uses `p < x`).
* `twinShiftedSet x := (twinCoprimePrimes x).image (· + 2)`, sieved with density `1 / φ(d)`.

Exact identities (for `2 ≤ x`): `|A_x| = π(x) - 1`, and for odd `d ≥ 3`,
`#{p ∈ A : d ∣ p + 2} = π(x; d, d - 2)` — a single residue class `-2 (mod d)` coprime to `d`,
so the Grenié–Molteni / Johnston–Starichkova premise `External.JSLemma51Premise` (which
quantifies over *every* residue `a` coprime to `d`) applies verbatim with `a = d - 2`.
-/

namespace BuchstabSwitchingTwin

open BuchstabSwitching

section TwinSets

/-- Odd primes `p ≤ x` (primes coprime to the shift `2`). -/
def twinCoprimePrimes (x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ 2)

/-- The twin shifted set `{p + 2 | p ∈ twinCoprimePrimes x}`. -/
def twinShiftedSet (x : ℕ) : Finset ℕ :=
  (twinCoprimePrimes x).image (fun p => p + 2)

/-- Count of `p ∈ twinCoprimePrimes x` with `d ∣ p + 2`. -/
def twinDivMass (x d : ℕ) : ℕ :=
  ((twinCoprimePrimes x).filter (fun p => d ∣ p + 2)).card

/-- `A_{x, q^2}`: odd primes `p ≤ x` with `q ^ 2 ∣ p + 2`. -/
def squareDivisibleTwin (x q : ℕ) : Finset ℕ :=
  (twinCoprimePrimes x).filter (fun p => q ^ 2 ∣ p + 2)

theorem two_not_mem_twinCoprimePrimes (x : ℕ) : 2 ∉ twinCoprimePrimes x := by
  simp [twinCoprimePrimes]

theorem mem_twinCoprimePrimes {x p : ℕ} :
    p ∈ twinCoprimePrimes x ↔ p ≤ x ∧ p.Prime ∧ p ≠ 2 := by
  simp only [twinCoprimePrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hpx, hp, hp2⟩
    exact ⟨hpx, hp, fun h => hp2 (h ▸ dvd_rfl)⟩
  · rintro ⟨hpx, hp, hp2⟩
    exact ⟨hpx, hp, fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)⟩

theorem filter_prime_range_eq_insert_two {x : ℕ} (hx : 2 ≤ x) :
    (Finset.range (x + 1)).filter Nat.Prime = insert 2 (twinCoprimePrimes x) := by
  ext p
  rw [Finset.mem_insert, mem_twinCoprimePrimes, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨hpx, hp⟩
    by_cases h2 : p = 2
    · exact Or.inl h2
    · exact Or.inr ⟨hpx, hp, h2⟩
  · rintro (rfl | ⟨hpx, hp, _⟩)
    · exact ⟨hx, Nat.prime_two⟩
    · exact ⟨hpx, hp⟩

/-- Exact identity `|odd primes ≤ x| = π(x) - 1` for `2 ≤ x`. -/
theorem twinCoprimePrimes_card_eq_pi_sub_one {x : ℕ} (hx : 2 ≤ x) :
    ((twinCoprimePrimes x).card : ℝ) = (External.primeCounting (x : ℝ) : ℝ) - 1 := by
  have h : External.primeCounting (x : ℝ) = (twinCoprimePrimes x).card + 1 := by
    rw [External.primeCounting_nat, filter_prime_range_eq_insert_two hx,
      Finset.card_insert_of_notMem (two_not_mem_twinCoprimePrimes x)]
  rw [h]
  push_cast
  ring

theorem twinShiftedSet_card (x : ℕ) :
    (twinShiftedSet x).card = (twinCoprimePrimes x).card := by
  unfold twinShiftedSet
  exact Finset.card_image_of_injective _ (add_left_injective 2)

theorem sieveMass_twinShiftedSet (x : ℕ) :
    sieveMass (twinShiftedSet x) (fun _ => (1 : ℝ)) = ((twinCoprimePrimes x).card : ℝ) := by
  rw [sieveMass_const_one, twinShiftedSet_card]

/-- Exact identity `sieveMass (twinShiftedSet x) 1 = π(x) - 1` for `2 ≤ x`. -/
theorem sieveMass_twinShiftedSet_eq_pi_sub_one {x : ℕ} (hx : 2 ≤ x) :
    sieveMass (twinShiftedSet x) (fun _ => (1 : ℝ)) =
      (External.primeCounting (x : ℝ) : ℝ) - 1 := by
  rw [sieveMass_twinShiftedSet, twinCoprimePrimes_card_eq_pi_sub_one hx]

theorem twinShiftedSet_filter_dvd (x d : ℕ) :
    (twinShiftedSet x).filter (fun m => d ∣ m) =
      ((twinCoprimePrimes x).filter (fun p => d ∣ p + 2)).image (fun p => p + 2) := by
  ext m
  simp only [twinShiftedSet, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hd⟩
    exact ⟨p, ⟨hp, hd⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hd⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, hd⟩

theorem sieveDivMass_twinShiftedSet (x d : ℕ) :
    sieveDivMass (twinShiftedSet x) (fun _ => (1 : ℝ)) d = (twinDivMass x d : ℝ) := by
  rw [sieveDivMass_const_one, twinShiftedSet_filter_dvd,
    Finset.card_image_of_injective _ (add_left_injective 2)]
  rfl

end TwinSets

section ResidueClass

/-- `d ∣ p + 2 ↔ p ≡ d - 2 (mod d)` for `2 ≤ d`. -/
theorem dvd_add_two_iff_modEq {d p : ℕ} (hd : 2 ≤ d) :
    d ∣ p + 2 ↔ Nat.ModEq d p (d - 2) := by
  have hd0 : d - 2 + 2 ≡ 0 [MOD d] := by
    rw [Nat.sub_add_cancel hd]
    exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  constructor
  · intro h
    exact Nat.ModEq.add_right_cancel' 2 ((Nat.modEq_zero_iff_dvd.mpr h).trans hd0.symm)
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_right 2 h).trans hd0)

/-- For odd `d ≥ 2`, the residue `d - 2 ≡ -2 (mod d)` is coprime to `d`. -/
theorem coprime_sub_two_of_odd {d : ℕ} (hd : 2 ≤ d) (hodd : Odd d) :
    Nat.Coprime (d - 2) d := by
  have hg2 : Nat.gcd (d - 2) d ∣ 2 := by
    have h := Nat.dvd_sub (Nat.gcd_dvd_right (d - 2) d) (Nat.gcd_dvd_left (d - 2) d)
    rwa [Nat.sub_sub_self hd] at h
  have hgd : Nat.gcd (d - 2) d ∣ d := Nat.gcd_dvd_right _ _
  have hle : Nat.gcd (d - 2) d ≤ 2 := Nat.le_of_dvd (by norm_num) hg2
  show Nat.gcd (d - 2) d = 1
  obtain ⟨k, hk⟩ := hodd
  interval_cases h : Nat.gcd (d - 2) d
  · rw [zero_dvd_iff] at hg2
    omega
  · rfl
  · omega

/-- `Nat.Coprime d 2 → Odd d` (the twin replacement of the even-N hypothesis
`Nat.Coprime d N`). -/
theorem odd_of_coprime_two {d : ℕ} (h : Nat.Coprime d 2) : Odd d := by
  rcases Nat.even_or_odd d with he | ho
  · have h2 : 2 ∣ Nat.gcd d 2 := Nat.dvd_gcd (even_iff_two_dvd.mp he) dvd_rfl
    rw [Nat.Coprime.gcd_eq_one h] at h2
    exact absurd h2 (by norm_num)
  · exact ho

/-- For odd `d ≥ 3`: `{p ∈ twinCoprimePrimes x : d ∣ p + 2}` is exactly the set of primes
`p ≤ x` with `p ≡ d - 2 (mod d)` (the prime `2` is automatically excluded since `¬ d ∣ 4`). -/
theorem twin_filter_dvd_eq_filter_modEq {x d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    (twinCoprimePrimes x).filter (fun p => d ∣ p + 2) =
      (Finset.range (x + 1)).filter (fun p => p.Prime ∧ Nat.ModEq d p (d - 2)) := by
  ext p
  simp only [twinCoprimePrimes, Finset.mem_filter, Finset.mem_range]
  rw [dvd_add_two_iff_modEq (by omega : 2 ≤ d)]
  constructor
  · rintro ⟨⟨hp_lt, hp, _⟩, hmod⟩
    exact ⟨hp_lt, hp, hmod⟩
  · rintro ⟨hp_lt, hp, hmod⟩
    refine ⟨⟨hp_lt, hp, ?_⟩, hmod⟩
    intro h2
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst hp2
    have h4 : d ∣ 2 + 2 := (dvd_add_two_iff_modEq (by omega)).mpr hmod
    have hle : d ≤ 4 := Nat.le_of_dvd (by norm_num) h4
    obtain ⟨k, hk⟩ := hodd
    interval_cases d <;> omega

/-- Exact identity `twinDivMass x d = π(x; d, d - 2)` for odd `d ≥ 3`. -/
theorem twinDivMass_eq_primeCountingAP {x d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    twinDivMass x d = External.primeCountingAP (x : ℝ) d (d - 2) := by
  unfold twinDivMass External.primeCountingAP
  rw [Nat.floor_natCast, twin_filter_dvd_eq_filter_modEq hd hodd]

/-- Exact identity `sieveDivMass (twinShiftedSet x) 1 d = π(x; d, d - 2)` for odd `d ≥ 3`. -/
theorem sieveDivMass_twinShiftedSet_eq_piAP {x d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    sieveDivMass (twinShiftedSet x) (fun _ => (1 : ℝ)) d =
      (External.primeCountingAP (x : ℝ) d (d - 2) : ℝ) := by
  rw [sieveDivMass_twinShiftedSet, twinDivMass_eq_primeCountingAP hd hodd]

/-- Comparison with the even-N shifted set at `N = x`: `|A_x^{even-N}| ≤ |A_x^{twin}|` for `2 ≤ x`
(since `ω(x) ≥ 1`). -/
theorem shiftedCoprimePrimes_card_le_twin {x : ℕ} (hx : 2 ≤ x) :
    ((shiftedCoprimePrimes x).card : ℝ) ≤ ((twinCoprimePrimes x).card : ℝ) := by
  rw [shiftedCoprimePrimes_card_eq_pi_sub, twinCoprimePrimes_card_eq_pi_sub_one hx]
  have h1 : (1 : ℝ) ≤ (x.primeFactors.card : ℝ) := by
    have : 1 ≤ x.primeFactors.card :=
      Nat.succ_le_of_lt (Finset.Nonempty.card_pos (Nat.nonempty_primeFactors.mpr (by omega)))
    exact_mod_cast this
  linarith

end ResidueClass

end BuchstabSwitchingTwin
