import BuchstabSwitchingTwin.Remainder.RemBound
import BuchstabSwitchingTwin.Remainder.MainTerm

/-!
# Twin Prime-Square Divisible Counts and Normalized Remainder Envelope

Twin analogues of `squareDivisible_card_le_div`, `squareDivisible_card_le_add_rem`,
`squareDivisible_card_le_grh` and `abs_shifted_rem_div_card_le_epdNorm`
(`BuchstabSwitching.Sieve.ShiftedPrimeRemainder.SquaresAndMonotonicity`). The envelope
`epdNormFn` and its antitonicity `epd_norm_antitone` are reused unchanged.
-/

namespace BuchstabSwitchingTwin

open BuchstabSwitching

section TwinSquareDivisible

/-- Unconditional bound `|A_{x, q^2}| ≤ (x + 2) / q^2` valid for all `x, q : ℕ`. -/
theorem squareDivisibleTwin_card_le_div (x q : ℕ) :
    ((squareDivisibleTwin x q).card : ℝ) ≤ ((x : ℝ) + 2) / (q : ℝ) ^ 2 := by
  by_cases hq0 : q = 0
  · subst hq0
    have hempty : squareDivisibleTwin x 0 = ∅ := by
      ext p
      simp only [squareDivisibleTwin, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hdvd
      rw [zero_pow two_ne_zero, zero_dvd_iff] at hdvd
      omega
    simp [hempty]
  have hq2_pos : 0 < q ^ 2 := pow_pos (Nat.pos_of_ne_zero hq0) 2
  have hinj : Set.InjOn (fun p => (p + 2) / q ^ 2) (squareDivisibleTwin x q : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h₁ := (Finset.mem_filter.mp hp₁).2
    have h₂ := (Finset.mem_filter.mp hp₂).2
    have hmul : ((p₁ + 2) / q ^ 2) * q ^ 2 = ((p₂ + 2) / q ^ 2) * q ^ 2 := by
      dsimp only at hEq
      rw [hEq]
    rw [Nat.div_mul_cancel h₁, Nat.div_mul_cancel h₂] at hmul
    omega
  have hmaps : (squareDivisibleTwin x q).image (fun p => (p + 2) / q ^ 2) ⊆
      Finset.Icc 1 ((x + 2) / q ^ 2) := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨p, hp, rfl⟩
    have hp' := Finset.mem_filter.mp hp
    have hpx : p < x + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hp'.1).1
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hp'.2) hq2_pos,
      Nat.div_le_div_right (by omega)⟩
  have hcard_le : (squareDivisibleTwin x q).card ≤ (x + 2) / q ^ 2 := by
    calc (squareDivisibleTwin x q).card
        = ((squareDivisibleTwin x q).image (fun p => (p + 2) / q ^ 2)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 ((x + 2) / q ^ 2)).card := Finset.card_le_card hmaps
      _ = (x + 2) / q ^ 2 := by simp
  have hq2_real_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by exact_mod_cast hq2_pos
  rw [le_div_iff₀ hq2_real_pos]
  have h := (Nat.le_div_iff_mul_le hq2_pos).mp hcard_le
  exact_mod_cast h

theorem squareDivisibleTwin_card_eq_sieveDivMass (x q : ℕ) :
    ((squareDivisibleTwin x q).card : ℝ) =
      sieveDivMass (twinShiftedSet x) (fun _ => (1 : ℝ)) (q ^ 2) := by
  rw [sieveDivMass_twinShiftedSet]
  rfl

/-- Elementary decomposition `|A_{x, q^2}| ≤ |A_x| / (q(q-1)) + |r_x(q^2)|` for prime `q`. -/
theorem squareDivisibleTwin_card_le_add_rem {x q : ℕ} (hq : q.Prime) :
    ((squareDivisibleTwin x q).card : ℝ) ≤
      ((twinCoprimePrimes x).card : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) +
        |sieveRem (twinShiftedSet x) (fun _ => (1 : ℝ))
          (fun d => 1 / (Nat.totient d : ℝ)) (q ^ 2)| := by
  have htot : (Nat.totient (q ^ 2) : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
    have hnat : Nat.totient (q ^ 2) = q * (q - 1) := by
      rw [Nat.totient_prime_pow hq (by norm_num)]
      ring_nf
    have hq1 : 1 ≤ q := hq.one_lt.le
    rw [hnat]
    push_cast [hq1]
    ring
  have hrem := sieveDivMass_eq_main_add_rem (twinShiftedSet x) (fun _ => (1 : ℝ))
    (fun d => 1 / (Nat.totient d : ℝ)) (q ^ 2)
  rw [squareDivisibleTwin_card_eq_sieveDivMass, hrem, sieveMass_twinShiftedSet, htot]
  have hle : sieveRem (twinShiftedSet x) (fun _ => (1 : ℝ))
      (fun d => 1 / (Nat.totient d : ℝ)) (q ^ 2) ≤
      |sieveRem (twinShiftedSet x) (fun _ => (1 : ℝ))
        (fun d => 1 / (Nat.totient d : ℝ)) (q ^ 2)| :=
    le_abs_self _
  have hdiv : (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) * ((twinCoprimePrimes x).card : ℝ) =
      ((twinCoprimePrimes x).card : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by ring
  linarith

/-- Under GRH, for an odd prime `q` (`q ≠ 2`) with `q^2 ≤ √x`,
`|A_{x, q^2}| ≤ |A_x| / (q(q-1)) + (c_π(X_lo) + 1/(16π)) √x log x + ω_ub(x)`. -/
theorem squareDivisibleTwin_card_le_grh {li2 X_lo : ℝ} {x q : ℕ}
    (hGRH : External.DirichletLNonvanishingRightOfHalf)
    (hCls : ClassicalPrimePremises li2)
    (hX_lo : 4 * (10 : ℝ) ^ 18 ≤ X_lo) (hX_x : X_lo ≤ (x : ℝ))
    (hq : q.Prime) (hq2 : q ≠ 2) (hq2_sqrt : ((q ^ 2 : ℕ) : ℝ) ≤ Real.sqrt (x : ℝ)) :
    ((squareDivisibleTwin x q).card : ℝ) ≤
      ((twinCoprimePrimes x).card : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) +
        ((External.c_pi X_lo li2 + 1 / (16 * Real.pi)) * Real.sqrt (x : ℝ) * Real.log (x : ℝ) +
          External.omegaUpperFn (x : ℝ)) := by
  have hq2_ge3 : 3 ≤ q ^ 2 := by
    have h2 : 2 ≤ q := hq.two_le
    nlinarith
  have hodd : Odd (q ^ 2) := (hq.odd_of_ne_two hq2).pow
  have hbd := twin_rem_bound hGRH hCls hX_lo hX_x hq2_ge3 hq2_sqrt hodd
  linarith [squareDivisibleTwin_card_le_add_rem (x := x) hq]

end TwinSquareDivisible

section TwinEpdNorm

/-- Combined normalized remainder bound: for `4 * 10^18 ≤ X_lo ≤ x`, odd `3 ≤ d ≤ √x`,
`|r_x(d)| / |A_x| ≤ epdNormFn X_lo li2 X_lo`. -/
theorem abs_twin_rem_div_card_le_epdNorm {li2 X_lo : ℝ} {x d : ℕ}
    (hGRH : External.DirichletLNonvanishingRightOfHalf)
    (hCls : ClassicalPrimePremises li2)
    (hX_lo : 4 * (10 : ℝ) ^ 18 ≤ X_lo) (hX_x : X_lo ≤ (x : ℝ))
    (hd : 3 ≤ d) (hd_sqrt : (d : ℝ) ≤ Real.sqrt (x : ℝ)) (hodd : Odd d) :
    |sieveRem (twinShiftedSet x) (fun _ => (1 : ℝ)) (fun k => 1 / (Nat.totient k : ℝ)) d| /
        ((twinCoprimePrimes x).card : ℝ) ≤
      epdNormFn X_lo li2 X_lo := by
  have hx_real : 4 * (10 : ℝ) ^ 18 ≤ (x : ℝ) := hX_lo.trans hX_x
  have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le (by norm_num) hx_real
  have hlogx_pos : 0 < Real.log (x : ℝ) := by
    linarith [forty_le_log_of_four_mul_pow18 hx_real]
  have hS : External.SchoenfeldRHBound li2 := hCls.schoenfeld hGRH
  have hli2_nonneg : 0 ≤ li2 := (li2_bounds_of_schoenfeld hS).1.le.trans' (by norm_num)
  have hrem := twin_rem_bound hGRH hCls hX_lo hX_x hd hd_sqrt hodd
  have hcard := twinShiftedSet_card_gt_div_log hGRH hCls hx_real
  set B : ℝ := (External.c_pi X_lo li2 + 1 / (16 * Real.pi)) * Real.sqrt (x : ℝ) *
      Real.log (x : ℝ) + External.omegaUpperFn (x : ℝ) with hB
  have hdiv :
      |sieveRem (twinShiftedSet x) (fun _ => (1 : ℝ)) (fun k => 1 / (Nat.totient k : ℝ)) d| /
          ((twinCoprimePrimes x).card : ℝ) ≤ B / ((x : ℝ) / Real.log (x : ℝ)) := by
    have h1 :
        |sieveRem (twinShiftedSet x) (fun _ => (1 : ℝ)) (fun k => 1 / (Nat.totient k : ℝ)) d| /
            ((twinCoprimePrimes x).card : ℝ) ≤ B / ((twinCoprimePrimes x).card : ℝ) :=
      div_le_div_of_nonneg_right hrem (Nat.cast_nonneg _)
    have hB_nonneg : 0 ≤ B := (abs_nonneg _).trans hrem
    exact h1.trans (div_le_div_of_nonneg_left hB_nonneg (div_pos hx_pos hlogx_pos) hcard.le)
  have heq : B / ((x : ℝ) / Real.log (x : ℝ)) = epdNormFn X_lo li2 (x : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hx_pos
    have hsq : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) := Real.mul_self_sqrt hx_pos.le
    have hterm :
        (External.c_pi X_lo li2 + 1 / (16 * Real.pi)) *
            (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2) / (x : ℝ) =
          (External.c_pi X_lo li2 + 1 / (16 * Real.pi)) * (Real.log (x : ℝ)) ^ 2 /
            Real.sqrt (x : ℝ) := by
      conv_lhs => rhs; rw [← hsq]
      field_simp [hsqrt_pos.ne']
    unfold epdNormFn
    rw [hB]
    calc ((External.c_pi X_lo li2 + 1 / (16 * Real.pi)) * Real.sqrt (x : ℝ) * Real.log (x : ℝ) +
            External.omegaUpperFn (x : ℝ)) / ((x : ℝ) / Real.log (x : ℝ))
        = (External.c_pi X_lo li2 + 1 / (16 * Real.pi)) *
            (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2) / (x : ℝ) +
            External.omegaUpperFn (x : ℝ) * Real.log (x : ℝ) / (x : ℝ) := by
          field_simp [hx_pos.ne', hlogx_pos.ne']
      _ = (External.c_pi X_lo li2 + 1 / (16 * Real.pi)) * (Real.log (x : ℝ)) ^ 2 /
            Real.sqrt (x : ℝ) +
            External.omegaUpperFn (x : ℝ) * Real.log (x : ℝ) / (x : ℝ) := by rw [hterm]
  rw [heq] at hdiv
  exact hdiv.trans (epd_norm_antitone hX_lo hli2_nonneg hX_x)

end TwinEpdNorm

end BuchstabSwitchingTwin
