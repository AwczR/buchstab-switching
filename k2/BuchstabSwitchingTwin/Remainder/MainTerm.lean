import BuchstabSwitchingTwin.Remainder.Basic

/-!
# Twin `|A_x| > x / log x` and `Li(x) / |A_x|` Ratio Bound

Twin analogues of `shiftedSet_card_gt_div_log` and `offsetLogIntegral_div_shiftedSet_card_le`
(`BuchstabSwitching.Sieve.ShiftedPrimeRemainder.MainTermAndLiRatio`). Both follow from the
Goldbach statements at `N = x` via the comparison `shiftedCoprimePrimes_card_le_twin`
(`π(x) - ω(x) ≤ π(x) - 1`), so they hold under exactly the same premises with exactly the
same explicit envelopes.
-/

namespace BuchstabSwitchingTwin

open BuchstabSwitching

section TwinMainTerm

/-- Twin analogue of Johnston–Starichkova Lemma 3.1: `x / log x < |A_x|` for `x ≥ 4 * 10^18`. -/
theorem twinShiftedSet_card_gt_div_log {li2 : ℝ} {x : ℕ}
    (hGRH : External.DirichletLNonvanishingRightOfHalf)
    (hCls : ClassicalPrimePremises li2)
    (hx : 4 * (10 : ℝ) ^ 18 ≤ (x : ℝ)) :
    (x : ℝ) / Real.log (x : ℝ) < ((twinCoprimePrimes x).card : ℝ) := by
  have hx2 : 2 ≤ x := by
    have : (2 : ℝ) ≤ (x : ℝ) := le_trans (by norm_num) hx
    exact_mod_cast this
  exact (shiftedSet_card_gt_div_log hGRH hCls hx).trans_le (shiftedCoprimePrimes_card_le_twin hx2)

/-- Twin analogue of `li_ratio_ub`: uniformly for `4 * 10^18 ≤ X_lo ≤ x`,
`Li(x) / |A_x| ≤ (1 - (√X_lo (log X_lo)^2 / (8π) + ω_ub(X_lo) log X_lo) / X_lo)⁻¹`. -/
theorem offsetLogIntegral_div_twinShiftedSet_card_le {li2 X_lo : ℝ} {x : ℕ}
    (hGRH : External.DirichletLNonvanishingRightOfHalf)
    (hCls : ClassicalPrimePremises li2)
    (hX_lo : 4 * (10 : ℝ) ^ 18 ≤ X_lo) (hX_x : X_lo ≤ (x : ℝ)) :
    External.offsetLogIntegral (x : ℝ) / ((twinCoprimePrimes x).card : ℝ) ≤
      (1 - (Real.sqrt X_lo * (Real.log X_lo) ^ 2 / (8 * Real.pi) +
        External.omegaUpperFn X_lo * Real.log X_lo) / X_lo)⁻¹ := by
  have hx_real : 4 * (10 : ℝ) ^ 18 ≤ (x : ℝ) := hX_lo.trans hX_x
  have hx2r : (2 : ℝ) ≤ (x : ℝ) := le_trans (by norm_num) hx_real
  have hx2 : 2 ≤ x := by exact_mod_cast hx2r
  have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hG_pos : 0 < ((shiftedCoprimePrimes x).card : ℝ) :=
    lt_trans (div_pos hx_pos hlog_pos) (shiftedSet_card_gt_div_log hGRH hCls hx_real)
  have hLi_nonneg : 0 ≤ External.offsetLogIntegral (x : ℝ) :=
    External.offsetLogIntegral_nonneg hx2r
  have hle :
      External.offsetLogIntegral (x : ℝ) / ((twinCoprimePrimes x).card : ℝ) ≤
        External.offsetLogIntegral (x : ℝ) / ((shiftedCoprimePrimes x).card : ℝ) :=
    div_le_div_of_nonneg_left hLi_nonneg hG_pos (shiftedCoprimePrimes_card_le_twin hx2)
  exact hle.trans (offsetLogIntegral_div_shiftedSet_card_le hGRH hCls hX_lo hX_x)

end TwinMainTerm

end BuchstabSwitchingTwin
