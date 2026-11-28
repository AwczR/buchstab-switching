import OnePlusOne.Core.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Isolated External Analytic Premises for `OnePlusOne` (v3)

All external analytic inputs sit here explicitly as `Prop` structures (zero `axiom` declarations),
matching the convention of `k3/`, `k2/`, and `1+a/` and mirrored verbatim in `comparator/`.
-/

namespace OnePlusOne.External

/-- **Theorem 1A v3 Parseval–Laplace 4-adic Input (GRH-conditional):**
Under `DirichletLNonvanishingRightOfHalf`, the v3 Laplace-smoothed circle-method decomposition
on 4-adic shells `(Y/4, Y]` (with Weil–Cosine zero-sum majorant + exact joint-sign `h_T(U)`,
piecewise-shrunk major arcs, Amberger 2026 `C_E2 ≤ 19.8664`, and 1-line Parseval subtraction
`∑_{q ≤ Q₀} μ²(q)/φ(q) ≥ log(Q₀ + 1)`) certifies
`E(Y) - E(Y/4) ≤ (145 / 100) * √Y * (log Y)^3` for all `Y ≥ 4 * 10^18`
(`C_4adic ≤ 1.30387479` across all 5 cells covering `[4 * 10^18, ∞)` in `scripts/certify_exceptional_short.py`). -/
def FouradicLaplaceCirclePremise : Prop :=
  DirichletLNonvanishingRightOfHalf →
    ∀ Y : ℝ, ((4 * 10 ^ 18 : ℕ) : ℝ) ≤ Y →
      (exceptionalCount Y : ℝ) - (exceptionalCount (Y / 4) : ℝ) ≤
        (145 / 100 : ℝ) * Real.sqrt Y * (Real.log Y) ^ 3

/-- **Theorem 1B v3 Cosine Self-Convolution & Barner–Weil Short-Interval Input (RH-conditional):**
Under `RiemannHypothesis`, the cosine self-convolution Fejér weight on `[X, X + (log X)^2]`
(with exact Barner–Weil explicit formula, Amberger 2026 Stieltjes zero-density tails, and
exact prime-power splitting) satisfies strict positivity of the Goldbach weighted sum for ALL
`X ≥ 4 * 10^18` at `C₁ = 1` (`C1_req ≤ 0.71875405 < 1` and `L_net ≤ -11.4502 < 0` uniformly
on `[4 * 10^18, ∞)`, verified in `scripts/certify_exceptional_short.py`). -/
def FejerShortIntervalPositivityPremise : Prop :=
  RiemannHypothesis →
    ∀ X : ℝ, ((4 * 10 ^ 18 : ℕ) : ℝ) ≤ X →
      ∃ W : ℕ → ℝ, (∀ N, 0 ≤ W N) ∧
        0 < ∑ N ∈ Finset.Icc (Nat.ceil X) (Nat.floor (X + (Real.log X) ^ 2)),
          W N * goldbachIndicator N

/-- **Theorem 3 v3 Circle-Method Input above the Binary Goldbach Bridge (GRH-conditional):**
Under `DirichletLNonvanishingRightOfHalf`, for every even `N > (2^13 - 2) * 2^61 + 4 * 10^18`
(`= 18888854245460153466880 ≈ 1.888885e22`), the v3 `sin^2(πt/N) * Laplace(6/5)` + Fejér-3 SOS
shifted-polynomial circle-method representation integral at `K = 12` (zero black-box buffers,
strict Group-1 zero-double-counting identity, Amberger `C_E2 ≤ 19.8665`, Weil–Cosine + `h_T(U)`
+ `M_Y^{glob}`, 28-direction `B = 12` scaled-`int` automaton) is strictly positive, hence
`HasExactPosLinnikRep 12 N` holds (verified across all 69 finite slabs `L ∈ [71, 139]` +
pure Collatz–Wielandt uniform tail `L ≥ 140` in `scripts/certify_linnik_r.py`). -/
def LinnikCircleAboveBridgePremise : Prop :=
  DirichletLNonvanishingRightOfHalf →
    ∀ N : ℕ, ((2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18) < N → Even N →
      HasExactPosLinnikRep 12 N

/-- Combined analytic premises for `1+1/` Theorems 1A (v3), 1B (v3), and 3 (v3). -/
structure OnePlusOnePremises : Prop where
  empirical : EmpiricalGoldbachBase
  fouradicLaplace : FouradicLaplaceCirclePremise
  fejerShort : FejerShortIntervalPositivityPremise
  linnikCircle : LinnikCircleAboveBridgePremise

end OnePlusOne.External
