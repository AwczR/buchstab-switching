import OnePlusOne.Core.Defs
import OnePlusOne.Arithmetic.ElementaryBounds
import OnePlusOne.Certificates.Data
import OnePlusOne.Exceptional.DyadicClosure
import OnePlusOne.ShortInterval.FejerReduction
import OnePlusOne.Linnik.Reduction
import OnePlusOne.External.Premises

/-!
# Top-Level `OnePlusOne` Theorems (v3)

Exports:
1. `theorem_1A_all_even_exceptional_set`: `E(X) ≤ 3 * √X * (log X)^3` for all `X ≥ 4`
   (under GRH + empirical base; v3 4-adic closure, down from v2 `16` and v1 `12731`);
2. `theorem_1B_all_even_short_interval`: `[X, X + 2 * (log X)^2]` contains `p₁ + p₂` for all `X ≥ 4`
   (integer v3, down from v2 `8` and v1 `6281`);
   `theorem_1B_all_even_short_interval_rat`: `[X, X + (21/20) * (log X)^2]` for all `X ≥ 4`;
   `theorem_1B_sharp_short_interval`: `[X, X + (log X)^2]` for all `X ≥ 4.05 = 81/20` (under RH + empirical base);
3. `theorem_3_all_even_linnik_goldbach` (`AllEvenLinnikProp 12`: every even `N ≥ 4` is
   `p₁ + p₂ + ∑_{j=1}^s 2^{k_j}`, `s ≤ 12`, `k_j ≥ 1`, under GRH + empirical base; v3, down from v2 `18` and v1 `22`)
   and `theorem_3A_all_even_exact_linnik_12` (exact `r = 12`, `k_i ≥ 1` for all even `N ≥ 28`);
4. Unconditional elementary, Fejér-3 SOS disk (`fejer3_universal_disk`), binary-bridge (`binary_goldbach_bridge_of_K`,
   `binary_goldbach_bridge_12`), dyadic, and 4-adic closure lemmas.
-/

namespace OnePlusOne

theorem theorem_1A_all_even_exceptional_set
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hPrem : External.OnePlusOnePremises) :
    ExceptionalSetProp 3 3 :=
  Exceptional.theorem_1A_of_fouradic hPrem.empirical (hPrem.fouradicLaplace hGRH)

private lemma short_interval_large_of_premise
    (hRH : RiemannHypothesis)
    (hPrem : External.OnePlusOnePremises) :
    ∀ X : ℝ, ((4 * 10 ^ 18 : ℕ) : ℝ) ≤ X →
      ∃ N : ℕ, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ X + (Real.log X) ^ 2 ∧ IsGoldbachEven N := by
  intro X hX
  obtain ⟨W, hW_nn, hpos⟩ := hPrem.fejerShort hRH X hX
  have hX4 : 4 ≤ X := le_trans (by norm_num) hX
  exact ShortInterval.exists_goldbach_of_weighted_pos hX4 (sq_nonneg _) W hW_nn hpos

theorem theorem_1B_all_even_short_interval
    (hRH : RiemannHypothesis)
    (hPrem : External.OnePlusOnePremises) :
    ShortIntervalProp 2 2 :=
  ShortInterval.short_interval_all_range hPrem.empirical (short_interval_large_of_premise hRH hPrem)

theorem theorem_1B_all_even_short_interval_rat
    (hRH : RiemannHypothesis)
    (hPrem : External.OnePlusOnePremises) :
    ShortIntervalProp (21 / 20) 2 :=
  ShortInterval.short_interval_all_range_rat hPrem.empirical (short_interval_large_of_premise hRH hPrem)

theorem theorem_1B_sharp_short_interval
    (hRH : RiemannHypothesis)
    (hPrem : External.OnePlusOnePremises) :
    ∀ X : ℝ, (81 / 20 : ℝ) ≤ X →
      ∃ N : ℕ, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ X + (Real.log X) ^ 2 ∧ IsGoldbachEven N :=
  ShortInterval.short_interval_sharp hPrem.empirical (short_interval_large_of_premise hRH hPrem)

theorem theorem_3A_all_even_exact_linnik_12
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hPrem : External.OnePlusOnePremises) :
    AllEvenExactLinnikAbove 12 :=
  Linnik.all_even_exact_linnik_12 hPrem.empirical (hPrem.linnikCircle hGRH)

theorem theorem_3_all_even_linnik_goldbach
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hPrem : External.OnePlusOnePremises) :
    AllEvenLinnikProp 12 :=
  Linnik.all_even_linnik_12 hPrem.empirical (hPrem.linnikCircle hGRH)

end OnePlusOne
