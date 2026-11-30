import BuchstabSwitchingTwin.Sieve.Soundness
import Mathlib.Algebra.BigOperators.Associated

/-!
# Lemma 2.1 `S₄` Bonus Hook for Twin Chen Switching

Twin analogue of `BuchstabSwitchingK2.Sieve.ChenSwitching.Lemma21Hook`: `s4Twin x z w` is the
subset of `sievedTwin x z` whose shifts `p + 2` have at least `3` distinct prime divisors in
`midPrimes z w`; such `p` are bad and receive weight `≥ 3` when `w ≤ y`, giving the strengthened
balance `switchingBalanceTwinWithS4`.
-/

namespace BuchstabSwitchingTwin

open BuchstabSwitchingK2

private theorem omegaMult_prod_primes (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) :
    omegaMult (∏ q ∈ T, q) = T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : a.Prime := hT a (Finset.mem_insert_self a s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hprod_pos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (hs q hq).pos
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has,
      omegaMult_mul ha.ne_zero hprod_pos.ne', omegaMult_prime ha, ih hs]
    omega

/-- `p ∈ sievedTwin x z` with at least `3` distinct prime divisors of `p + 2` in `[z, w)`. -/
def s4Twin (x z w : ℕ) : Finset ℕ :=
  (sievedTwin x z).filter (fun p => 3 ≤ ((midPrimes z w).filter (fun q => q ∣ p + 2)).card)

/-- Twin Chen switching balance augmented by the `(1 / 2) * |S₄|` Lemma 2.1 bonus term. -/
def switchingBalanceTwinWithS4 (x z y w : ℕ) : ℚ :=
  switchingBalanceTwin x z y + (1 / 2 : ℚ) * ((s4Twin x z w).card : ℚ)

/-- Every `p ∈ s4Twin x z w` satisfies `¬ omegaMult (p + 2) ≤ 2`. -/
theorem s4Twin_subset_bad (x z w : ℕ) :
    s4Twin x z w ⊆ (sievedTwin x z).filter (fun p => ¬ omegaMult (p + 2) ≤ 2) := by
  intro p hp
  have hpA : p ∈ sievedTwin x z := (Finset.mem_filter.mp hp).1
  have hcard3 : 3 ≤ ((midPrimes z w).filter (fun q => q ∣ p + 2)).card :=
    (Finset.mem_filter.mp hp).2
  refine Finset.mem_filter.mpr ⟨hpA, ?_⟩
  set S := (midPrimes z w).filter (fun q => q ∣ p + 2)
  have hS_prime : ∀ q ∈ S, q.Prime := fun q hq =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
  have hS_dvd : ∀ q ∈ S, q ∣ p + 2 := fun q hq => (Finset.mem_filter.mp hq).2
  have hprod_dvd : (∏ q ∈ S, q) ∣ p + 2 :=
    Finset.prod_primes_dvd (p + 2) (fun q hq => (hS_prime q hq).prime) hS_dvd
  rcases hprod_dvd with ⟨u, hu_eq⟩
  have hprod_pos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hS_prime q hq).pos
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (fun h => by subst h; simp at hu_eq)
  have homega : omegaMult (p + 2) = S.card + omegaMult u := by
    rw [hu_eq, omegaMult_mul hprod_pos.ne' hu_pos.ne', omegaMult_prod_primes S hS_prime]
  omega

/-- Strengthened double-counting bound with extra weight `1` on `s4Twin x z w`. -/
theorem card_sieved_sub_good2_with_s4_le (x z y w : ℕ)
    (hz2 : 2 ≤ z) (hzy : z ≤ y) (hwy : w ≤ y) (hy3 : x + 2 ≤ y ^ 3) :
    2 * ((sievedTwin x z).filter (fun p => ¬ omegaMult (p + 2) ≤ 2)).card +
        (s4Twin x z w).card ≤
      (∑ q ∈ midPrimes z y,
        ((divisibleSievedTwin x z q).card + (squareDivisibleTwinBase x q).card)) +
        ((sievedBSet x z y).card + (smallPrimes y).card) := by
  set A := sievedTwin x z
  set Abad := A.filter (fun p => ¬ omegaMult (p + 2) ≤ 2)
  set M := midPrimes z y
  have hmid_sub : midPrimes z w ⊆ M :=
    Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hwy)
  have hpoint : ∀ p ∈ Abad,
      (if p ∈ s4Twin x z w then 3 else 2) ≤
        (M.filter (fun q => q ∣ p + 2)).card + (M.filter (fun q => q ^ 2 ∣ p + 2)).card +
          ((if p ∈ sievedBSet x z y then 1 else 0) + (if p ∈ smallPrimes y then 1 else 0)) := by
    intro p hp
    by_cases hp4 : p ∈ s4Twin x z w
    · have hcard_w : 3 ≤ ((midPrimes z w).filter (fun q => q ∣ p + 2)).card :=
        (Finset.mem_filter.mp hp4).2
      have hcard_y : 3 ≤ (M.filter (fun q => q ∣ p + 2)).card :=
        le_trans hcard_w (Finset.card_le_card (Finset.filter_subset_filter _ hmid_sub))
      simp only [hp4, ↓reduceIte]
      omega
    · simp only [hp4, ↓reduceIte]
      exact bad_pointwise_weight_ge_two hz2 hzy hy3 hp
  have hAbad_sum :
      2 * Abad.card + (s4Twin x z w).card =
        ∑ p ∈ Abad, (if p ∈ s4Twin x z w then 3 else 2) := by
    have hsplit_ite :
        ∑ p ∈ Abad, (if p ∈ s4Twin x z w then 3 else 2) =
          ∑ p ∈ Abad, (2 + if p ∈ s4Twin x z w then 1 else 0) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p ∈ s4Twin x z w <;> simp [hp]
    rw [hsplit_ite, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm,
      ← Finset.card_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (s4Twin_subset_bad x z w)]
  have hsub : Abad ⊆ A := Finset.filter_subset _ _
  calc 2 * Abad.card + (s4Twin x z w).card
    _ = ∑ p ∈ Abad, (if p ∈ s4Twin x z w then 3 else 2) := hAbad_sum
    _ ≤ ∑ p ∈ Abad,
          ((M.filter (fun q => q ∣ p + 2)).card + (M.filter (fun q => q ^ 2 ∣ p + 2)).card +
            ((if p ∈ sievedBSet x z y then 1 else 0) + (if p ∈ smallPrimes y then 1 else 0))) :=
        Finset.sum_le_sum hpoint
    _ ≤ ∑ p ∈ A,
          ((M.filter (fun q => q ∣ p + 2)).card + (M.filter (fun q => q ^ 2 ∣ p + 2)).card +
            ((if p ∈ sievedBSet x z y then 1 else 0) + (if p ∈ smallPrimes y then 1 else 0))) :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ (∑ q ∈ M, ((divisibleSievedTwin x z q).card + (squareDivisibleTwinBase x q).card)) +
          ((sievedBSet x z y).card + (smallPrimes y).card) :=
        sum_pointwise_weight_le x z y

/-- Deterministic twin Chen switching lower bound over `ℚ` with the `S₄` bonus term. -/
theorem switchingBalanceTwinWithS4_le_card_good (x z y w : ℕ)
    (hz2 : 2 ≤ z) (hzy : z ≤ y) (hwy : w ≤ y) (hy3 : x + 2 ≤ y ^ 3) :
    switchingBalanceTwinWithS4 x z y w ≤ (goodTwin x).card := by
  have hsplit := card_sieved_le_good_add_bad x z
  have hbad := card_sieved_sub_good2_with_s4_le x z y w hz2 hzy hwy hy3
  have hnat : 2 * (sievedTwin x z).card + (s4Twin x z w).card ≤
      2 * (goodTwin x).card +
        ((∑ q ∈ midPrimes z y,
            ((divisibleSievedTwin x z q).card + (squareDivisibleTwinBase x q).card)) +
          ((sievedBSet x z y).card + (smallPrimes y).card)) := by
    omega
  have hq : (2 : ℚ) * ((sievedTwin x z).card : ℚ) + ((s4Twin x z w).card : ℚ) ≤
      (2 : ℚ) * ((goodTwin x).card : ℚ) +
        ((∑ q ∈ midPrimes z y,
            (((divisibleSievedTwin x z q).card : ℚ) + ((squareDivisibleTwinBase x q).card : ℚ))) +
          (((sievedBSet x z y).card : ℚ) + ((smallPrimes y).card : ℚ))) := by
    exact_mod_cast hnat
  unfold switchingBalanceTwinWithS4 switchingBalanceTwin
  linarith

/-- Quantitative `S₄` form: `n < switchingBalanceTwinWithS4 x z y w` gives an odd prime
`p ∈ [n, x)` with `omegaMult (p + 2) ≤ 2`. -/
theorem exists_prime_ge_omegaMult_add_two_le_two_of_switchingWithS4_gt (x z y w n : ℕ)
    (hz2 : 2 ≤ z) (hzy : z ≤ y) (hwy : w ≤ y) (hy3 : x + 2 ≤ y ^ 3)
    (hgt : (n : ℚ) < switchingBalanceTwinWithS4 x z y w) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 2 ∧ n ≤ p ∧ p < x ∧ omegaMult (p + 2) ≤ 2 := by
  have hle := switchingBalanceTwinWithS4_le_card_good x z y w hz2 hzy hwy hy3
  have hcard_q : (n : ℚ) < ((goodTwin x).card : ℚ) := lt_of_lt_of_le hgt hle
  have hcard : n < (goodTwin x).card := by exact_mod_cast hcard_q
  exact exists_good_ge_of_lt_card x n hcard

/-- Strictly positive `S₄`-augmented twin balance yields a prime `p < x` with
`omegaMult (p + 2) ≤ 2`. -/
theorem exists_prime_omegaMult_add_two_le_two_of_switchingWithS4_pos (x z y w : ℕ)
    (hz2 : 2 ≤ z) (hzy : z ≤ y) (hwy : w ≤ y) (hy3 : x + 2 ≤ y ^ 3)
    (hpos : 0 < switchingBalanceTwinWithS4 x z y w) :
    ∃ p : ℕ, p.Prime ∧ p < x ∧ omegaMult (p + 2) ≤ 2 := by
  obtain ⟨p, hp, -, -, hpx, hω⟩ :=
    exists_prime_ge_omegaMult_add_two_le_two_of_switchingWithS4_gt x z y w 0 hz2 hzy hwy hy3
      (by exact_mod_cast hpos)
  exact ⟨p, hp, hpx, hω⟩

end BuchstabSwitchingTwin
