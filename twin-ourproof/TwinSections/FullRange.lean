import TwinSections.Final
import TwinSections.External.GmPsiAp

/-!
# Full-range twin-prime Chen count: assembly from explicit premises

Target: for all real `x ≥ 3`, `c · x / log² x < T(x)`, where `T(x) = (twinCounted x).card`.

Three ranges:
* `log x ≥ 4600`: proved here under GRH (`twin_section_three_under_grh`).
* `L₁ ≤ log x < 4600`: `TwinMiddleRangeOfGm` — to be discharged by sieve-cell certificates that use
  the Grenié–Molteni bound `External.GmPsiApStatement` (proved upstream in mygo-math, Lean 4.36).
* `3 ≤ x`, `log x < L₁`: `TwinSmallRangePremise` — finite computation / published twin-prime counts.

All three enter as explicit `Prop` hypotheses; no new axioms.
-/

namespace TwinSections

open ChenSections

/-- The full-range statement with constant `c`. -/
def TwinFullRange (c : ℝ) : Prop :=
  ∀ x : ℝ, 3 ≤ x → c * x / (Real.log x) ^ 2 < (twinCounted x).card

/-- Small range: `3 ≤ x` and `log x < L₁` (finite computation). -/
def TwinSmallRangePremise (c L₁ : ℝ) : Prop :=
  ∀ x : ℝ, 3 ≤ x → Real.log x < L₁ → c * x / (Real.log x) ^ 2 < (twinCounted x).card

/-- Middle range `L₁ ≤ log x < 4600`, derived from the Grenié–Molteni bound
(sieve-cell certificates). -/
def TwinMiddleRangeOfGm (c L₁ : ℝ) : Prop :=
  External.GmPsiApStatement →
    ∀ x : ℝ, L₁ ≤ Real.log x → Real.log x < 4600 →
      c * x / (Real.log x) ^ 2 < (twinCounted x).card

theorem twin_full_range_of_premises {c L₁ : ℝ}
    (grh : ChenSections.GeneralizedRiemannHypothesis)
    (hc : c ≤ 0.0059 * Manuscript.singularSeries 2)
    (hGM : External.GmPsiApStatement)
    (hMid : TwinMiddleRangeOfGm c L₁)
    (hSmall : TwinSmallRangePremise c L₁) :
    TwinFullRange c := by
  intro x hx
  by_cases hL : 4600 ≤ Real.log x
  · have h := twin_section_three_under_grh grh x hL
    have hxpos : 0 < x := by linarith
    have hLpos : 0 < Real.log x := by linarith
    have : c * x / (Real.log x) ^ 2 ≤ 0.0059 * Manuscript.singularSeries 2 * x / (Real.log x) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hc hxpos.le
    linarith
  · push_neg at hL
    by_cases h1 : L₁ ≤ Real.log x
    · exact hMid hGM x h1 hL
    · exact hSmall x hx (lt_of_not_ge h1)

end TwinSections
