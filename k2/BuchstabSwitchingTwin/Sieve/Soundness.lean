import BuchstabSwitchingTwin.Sieve.Defs

/-!
# Soundness of Chen Switching for `Ω(p + 2) ≤ 2`

Twin analogue of `BuchstabSwitchingK2.Sieve.ChenSwitching.Soundness`: the deterministic
combinatorial weighted-sieve inequality `switchingBalanceTwin x z y ≤ #goodTwin x` over `ℚ`, and
existence of an odd prime `p < x` with `omegaMult (p + 2) ≤ 2` (and `p ≥ n` when the balance
exceeds `n`).
-/

namespace BuchstabSwitchingTwin

open BuchstabSwitchingK2

/-- Pointwise lower bound: every bad `p ∈ sievedTwin x z` with `¬ omegaMult (p + 2) ≤ 2`
contributes total weight at least `2`. -/
theorem bad_pointwise_weight_ge_two {x z y p : ℕ}
    (hz2 : 2 ≤ z) (hzy : z ≤ y) (hy3 : x + 2 ≤ y ^ 3)
    (hp : p ∈ (sievedTwin x z).filter (fun p => ¬ omegaMult (p + 2) ≤ 2)) :
    2 ≤ ((midPrimes z y).filter (fun q => q ∣ p + 2)).card +
      ((midPrimes z y).filter (fun q => q ^ 2 ∣ p + 2)).card +
      ((if p ∈ sievedBSet x z y then 1 else 0) + (if p ∈ smallPrimes y then 1 else 0)) := by
  set M := midPrimes z y
  have hpA : p ∈ sievedTwin x z := (Finset.mem_filter.mp hp).1
  have hp_not_le : ¬ omegaMult (p + 2) ≤ 2 := (Finset.mem_filter.mp hp).2
  have hpA' := Finset.mem_filter.mp hpA
  have hp_base : p ∈ twinBasePrimes x := hpA'.1
  have hp_rough : ∀ r : ℕ, r.Prime → ¬ r ∣ 2 → r < z → ¬ r ∣ p + 2 :=
    fun r hr hr2 hrz => hpA'.2 r (Finset.mem_range.mpr hrz) hr hr2
  have hpx : p < x := Finset.mem_range.mp (Finset.mem_filter.mp hp_base).1
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp_base).2.1
  have hp_odd : ¬ p ∣ 2 := (Finset.mem_filter.mp hp_base).2.2
  by_cases hsq : ∀ q ∈ M, ¬ q ^ 2 ∣ p + 2
  · by_cases hge2 : 2 ≤ (M.filter (fun q => q ∣ p + 2)).card
    · omega
    · have hle1 : (M.filter (fun q => q ∣ p + 2)).card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · -- No prime divisor in `[z, y)`: all prime factors of `p + 2` are `≥ y`.
        exfalso
        apply hp_not_le
        have hm_pos : 0 < p + 2 := by omega
        have hm_lt_y3 : p + 2 < y ^ 3 := lt_of_lt_of_le (by omega) hy3
        have hall : ∀ r : ℕ, r.Prime → r ∣ p + 2 → y ≤ r := by
          intro r hr hrm
          by_contra hlt
          push Not at hlt
          have hr2 : ¬ r ∣ 2 := not_dvd_two_of_dvd_add_two hp_prime hp_odd hr hrm
          have hrz : z ≤ r := by
            by_contra hltz
            push Not at hltz
            exact hp_rough r hr hr2 hltz hrm
          have hr_mem : r ∈ M.filter (fun q => q ∣ p + 2) := by
            simp only [M, midPrimes, Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨⟨hrz, hlt⟩, hr, hr2⟩, hrm⟩
          rw [Finset.card_eq_zero] at h0
          simp [h0] at hr_mem
        have hy1 : 1 ≤ y := le_trans (by omega) (le_trans hz2 hzy)
        have hlt3 := omegaMult_lt_of_lt_pow hm_pos hy1 hm_lt_y3 hall
        omega
      · -- Exactly one prime divisor in `[z, y)`: Chen pinch.
        rcases omegaMult_add_two_le_two_of_chen_pinch hz2 hzy hy3 hpx hp_prime hp_odd hp_rough
            hsq hle1 with hle2 | hp_mem
        · exact absurd hle2 hp_not_le
        · rw [Finset.mem_union] at hp_mem
          rcases hp_mem with hpB | hpS
          · have hB1 : (if p ∈ sievedBSet x z y then 1 else 0) = 1 := by simp [hpB]
            omega
          · have hS1 : (if p ∈ smallPrimes y then 1 else 0) = 1 := by simp [hpS]
            omega
  · push Not at hsq
    rcases hsq with ⟨q, hqM, hq2⟩
    have hq1 : q ∣ p + 2 := dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) hq2
    have hc1 : 1 ≤ (M.filter (fun r => r ∣ p + 2)).card :=
      Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqM, hq1⟩⟩
    have hc2 : 1 ≤ (M.filter (fun r => r ^ 2 ∣ p + 2)).card :=
      Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqM, hq2⟩⟩
    omega

/-- Upper bound for the total pointwise weight summed over `sievedTwin x z`. -/
theorem sum_pointwise_weight_le (x z y : ℕ) :
    ∑ p ∈ sievedTwin x z,
      (((midPrimes z y).filter (fun q => q ∣ p + 2)).card +
        ((midPrimes z y).filter (fun q => q ^ 2 ∣ p + 2)).card +
        ((if p ∈ sievedBSet x z y then 1 else 0) + (if p ∈ smallPrimes y then 1 else 0))) ≤
      (∑ q ∈ midPrimes z y,
        ((divisibleSievedTwin x z q).card + (squareDivisibleTwinBase x q).card)) +
        ((sievedBSet x z y).card + (smallPrimes y).card) := by
  set A := sievedTwin x z
  set M := midPrimes z y
  have hcomm1 : ∑ q ∈ M, (divisibleSievedTwin x z q).card =
      ∑ p ∈ A, (M.filter (fun q => q ∣ p + 2)).card := by
    simp only [divisibleSievedTwin, Finset.card_filter]
    exact Finset.sum_comm
  have hcomm2 : ∑ p ∈ A, (M.filter (fun q => q ^ 2 ∣ p + 2)).card ≤
      ∑ q ∈ M, (squareDivisibleTwinBase x q).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun q _ => ?_
    simp only [squareDivisibleTwinBase, Finset.card_filter]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hB : ∑ p ∈ A, (if p ∈ sievedBSet x z y then 1 else 0) ≤ (sievedBSet x z y).card := by
    rw [← Finset.card_filter]
    exact Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2
  have hS : ∑ p ∈ A, (if p ∈ smallPrimes y then 1 else 0) ≤ (smallPrimes y).card := by
    rw [← Finset.card_filter]
    exact Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2
  calc ∑ p ∈ A,
        ((M.filter (fun q => q ∣ p + 2)).card + (M.filter (fun q => q ^ 2 ∣ p + 2)).card +
          ((if p ∈ sievedBSet x z y then 1 else 0) + (if p ∈ smallPrimes y then 1 else 0)))
    _ = ((∑ p ∈ A, (M.filter (fun q => q ∣ p + 2)).card) +
          (∑ p ∈ A, (M.filter (fun q => q ^ 2 ∣ p + 2)).card)) +
          ((∑ p ∈ A, (if p ∈ sievedBSet x z y then 1 else 0)) +
            (∑ p ∈ A, (if p ∈ smallPrimes y then 1 else 0))) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ ((∑ q ∈ M, (divisibleSievedTwin x z q).card) +
          (∑ q ∈ M, (squareDivisibleTwinBase x q).card)) +
          ((sievedBSet x z y).card + (smallPrimes y).card) := by
        rw [← hcomm1]
        exact Nat.add_le_add (Nat.add_le_add_left hcomm2 _) (Nat.add_le_add hB hS)
    _ = (∑ q ∈ M, ((divisibleSievedTwin x z q).card + (squareDivisibleTwinBase x q).card)) +
          ((sievedBSet x z y).card + (smallPrimes y).card) := by
        rw [Finset.sum_add_distrib]

/-- Combinatorial double-counting bound on bad `p ∈ sievedTwin x z`. -/
theorem card_sieved_sub_good2_le (x z y : ℕ)
    (hz2 : 2 ≤ z) (hzy : z ≤ y) (hy3 : x + 2 ≤ y ^ 3) :
    2 * ((sievedTwin x z).filter (fun p => ¬ omegaMult (p + 2) ≤ 2)).card ≤
      (∑ q ∈ midPrimes z y,
        ((divisibleSievedTwin x z q).card + (squareDivisibleTwinBase x q).card)) +
        ((sievedBSet x z y).card + (smallPrimes y).card) := by
  set A := sievedTwin x z
  set Abad := A.filter (fun p => ¬ omegaMult (p + 2) ≤ 2)
  set M := midPrimes z y
  have hsub : Abad ⊆ A := Finset.filter_subset _ _
  calc 2 * Abad.card
    _ = ∑ _p ∈ Abad, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ Abad,
          ((M.filter (fun q => q ∣ p + 2)).card + (M.filter (fun q => q ^ 2 ∣ p + 2)).card +
            ((if p ∈ sievedBSet x z y then 1 else 0) + (if p ∈ smallPrimes y then 1 else 0))) :=
        Finset.sum_le_sum fun p hp => bad_pointwise_weight_ge_two hz2 hzy hy3 hp
    _ ≤ ∑ p ∈ A,
          ((M.filter (fun q => q ∣ p + 2)).card + (M.filter (fun q => q ^ 2 ∣ p + 2)).card +
            ((if p ∈ sievedBSet x z y then 1 else 0) + (if p ∈ smallPrimes y then 1 else 0))) :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ (∑ q ∈ M, ((divisibleSievedTwin x z q).card + (squareDivisibleTwinBase x q).card)) +
          ((sievedBSet x z y).card + (smallPrimes y).card) :=
        sum_pointwise_weight_le x z y

/-- Splits `sievedTwin x z` into good (`≤ 2`) and bad shifts. -/
theorem card_sieved_le_good_add_bad (x z : ℕ) :
    (sievedTwin x z).card ≤
      (goodTwin x).card +
        ((sievedTwin x z).filter (fun p => ¬ omegaMult (p + 2) ≤ 2)).card := by
  set A := sievedTwin x z
  set Agood := A.filter (fun p => omegaMult (p + 2) ≤ 2)
  set Abad := A.filter (fun p => ¬ omegaMult (p + 2) ≤ 2)
  have hsplit : Agood.card + Abad.card = A.card := by
    simp only [Agood, Abad, Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _p ∈ A, 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : omegaMult (p + 2) ≤ 2 <;> simp [hp]
    · simp
  have hAgood_sub : Agood ⊆ goodTwin x := by
    intro p hp
    have hpA : p ∈ A := (Finset.mem_filter.mp hp).1
    have hp_le : omegaMult (p + 2) ≤ 2 := (Finset.mem_filter.mp hp).2
    have hp_base : p ∈ twinBasePrimes x := (Finset.mem_filter.mp hpA).1
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hp_base).1, (Finset.mem_filter.mp hp_base).2.1,
        (Finset.mem_filter.mp hp_base).2.2, hp_le⟩
  have hAgood_le : Agood.card ≤ (goodTwin x).card :=
    Finset.card_le_card hAgood_sub
  omega

/-- Deterministic twin Chen switching lower bound over `ℚ`. -/
theorem switchingBalanceTwin_le_card_good (x z y : ℕ)
    (hz2 : 2 ≤ z) (hzy : z ≤ y) (hy3 : x + 2 ≤ y ^ 3) :
    switchingBalanceTwin x z y ≤ (goodTwin x).card := by
  have hsplit := card_sieved_le_good_add_bad x z
  have hbad := card_sieved_sub_good2_le x z y hz2 hzy hy3
  have hnat : 2 * (sievedTwin x z).card ≤ 2 * (goodTwin x).card +
      ((∑ q ∈ midPrimes z y,
          ((divisibleSievedTwin x z q).card + (squareDivisibleTwinBase x q).card)) +
        ((sievedBSet x z y).card + (smallPrimes y).card)) := by
    omega
  have hq : (2 : ℚ) * ((sievedTwin x z).card : ℚ) ≤ (2 : ℚ) * ((goodTwin x).card : ℚ) +
      ((∑ q ∈ midPrimes z y,
          (((divisibleSievedTwin x z q).card : ℚ) + ((squareDivisibleTwinBase x q).card : ℚ))) +
        (((sievedBSet x z y).card : ℚ) + ((smallPrimes y).card : ℚ))) := by
    exact_mod_cast hnat
  unfold switchingBalanceTwin
  linarith

/-- If the number of good odd primes below `x` exceeds `n`, one of them is `≥ n`. -/
theorem exists_good_ge_of_lt_card (x n : ℕ) (hcard : n < (goodTwin x).card) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 2 ∧ n ≤ p ∧ p < x ∧ omegaMult (p + 2) ≤ 2 := by
  by_contra hcon
  have hsub : goodTwin x ⊆ Finset.range n := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    rw [Finset.mem_range]
    by_contra hnp
    exact hcon ⟨p, hp'.2.1, hp'.2.2.1, by omega, Finset.mem_range.mp hp'.1, hp'.2.2.2⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_range] at hle
  omega

/-- Quantitative form: if `n < switchingBalanceTwin x z y`, there is an odd prime `p ∈ [n, x)`
with `omegaMult (p + 2) ≤ 2`. -/
theorem exists_prime_ge_omegaMult_add_two_le_two_of_switching_gt (x z y n : ℕ)
    (hz2 : 2 ≤ z) (hzy : z ≤ y) (hy3 : x + 2 ≤ y ^ 3)
    (hgt : (n : ℚ) < switchingBalanceTwin x z y) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 2 ∧ n ≤ p ∧ p < x ∧ omegaMult (p + 2) ≤ 2 := by
  have hle := switchingBalanceTwin_le_card_good x z y hz2 hzy hy3
  have hcard_q : (n : ℚ) < ((goodTwin x).card : ℚ) := lt_of_lt_of_le hgt hle
  have hcard : n < (goodTwin x).card := by exact_mod_cast hcard_q
  exact exists_good_ge_of_lt_card x n hcard

/-- Strictly positive twin Chen switching balance yields a prime `p < x` with
`omegaMult (p + 2) ≤ 2`. -/
theorem exists_prime_omegaMult_add_two_le_two_of_switching_pos (x z y : ℕ)
    (hz2 : 2 ≤ z) (hzy : z ≤ y) (hy3 : x + 2 ≤ y ^ 3)
    (hpos : 0 < switchingBalanceTwin x z y) :
    ∃ p : ℕ, p.Prime ∧ p < x ∧ omegaMult (p + 2) ≤ 2 := by
  obtain ⟨p, hp, -, -, hpx, hω⟩ :=
    exists_prime_ge_omegaMult_add_two_le_two_of_switching_gt x z y 0 hz2 hzy hy3
      (by exact_mod_cast hpos)
  exact ⟨p, hp, hpx, hω⟩

end BuchstabSwitchingTwin
