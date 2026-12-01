import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Prime-distribution premises of the switched side (explicit `Prop`s, not axioms)

`P(x) = Σ_{p ≤ x} p`. The two premises are `primes.py`'s `Pup`, `Plow`, for all `t ≥ 60`, with `x = e^t`.

* `PSumUp`:  `P(e^t) ≤ e^{2t} · Pup t`,
  `Pup t = (1 + 1/(2t) + 0.65/t²)/(2t) + t e^{-t/2}/15 + 8·10⁶ e^{-2t}`;
* `PSumLow`: `e^{2t} · Plow t ≤ P(e^t)`,
  `Plow t = (1 + 1/(2t) + 0.5/t²)/(2t) - t e^{-t/2}/15 - 8·10⁶ e^{-2t}`.

Range used: `t = log s` with `s` a switched-window prime, so `t ≥ log y - 1/100 ≥ 60`
(`yf·L ≥ 0.31·200`). The upper end grows with `L`: the chain reaches `L ≈ 4260`. Both premises are
therefore stated for every `t ≥ 60`; the derivation below is uniform in `t`.

**Justification.** The premises rest on Schoenfeld (1976), *Sharper bounds for the Chebyshev
functions θ(x) and ψ(x). II*, Math. Comp. 30, Corollary 1. Under RH it states
`|θ(x) - x| < √x log² x/(8π)` for `x ≥ 599`. Partial summation from `x₀ = 599` gives:
- `P(x) = P(x₀) + ∫_{x₀}^x u/log u du + [u E(u)/log u]_{x₀}^x - ∫_{x₀}^x E(u) d(u/log u)`,
  with `E = θ - u`.
- The boundary term at `x` is at most `e^{2t}·t e^{-t/2}/(8π)`.
- The last integral is at most `(1/(8π))∫√u log u du ≤ e^{2t}·(2/3) t e^{-t/2}/(8π)`.
  Together with the boundary term this is `(5/3)/(8π) = 0.06632 < 1/15`.
- The main term is `li(x²) - li(x₀²)`. For every `t ≥ 60`,
  `e^{2t}(1 + 1/(2t) + 0.5/t²)/(2t) ≤ li(e^{2t}) ≤ e^{2t}(1 + 1/(2t) + 0.65/t²)/(2t)`.
  This follows from `li(x) = x/l + x/l² + 2x/l³ + 6∫_2^x du/log⁴u + C` (`l = log x`, `C ≈ -18`).
  The integral is at least `3x/l⁴`, which gives the lower bound. It is at most
  `6e⁸ + 6x/(l⁴(1 - 8/l))`, which gives the relative term `0.75/(t³ - 4t²) ≤ 0.15/t²` for `t ≥ 9`.
- The constants at `x₀` (`P(599) = 29296`, `li(599²)`, the boundary term at `x₀`) total at most
  `8.9·10³ ≤ 8·10⁶`.

`ChenRay/scripts/psum_check.py` checks these constants with mpmath on `[60, 4300]` and checks the
uniform tail inequalities.
-/

namespace ChenRay.Switched

/-- `P(x) = Σ_{p ≤ x} p`. -/
noncomputable def psum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime, (p : ℝ)

noncomputable def Pup (t : ℝ) : ℝ :=
  (1 + 1 / (2 * t) + (13 / 20) / t ^ 2) / (2 * t) + t * Real.exp (-t / 2) / 15 +
    8000000 * Real.exp (-2 * t)

noncomputable def Plow (t : ℝ) : ℝ :=
  (1 + 1 / (2 * t) + (1 / 2) / t ^ 2) / (2 * t) - t * Real.exp (-t / 2) / 15 -
    8000000 * Real.exp (-2 * t)

/-- Upper bound for `Σ_{p ≤ e^t} p`, `t ≥ 60`. -/
def PSumUp : Prop := ∀ t : ℝ, 60 ≤ t → psum (Real.exp t) ≤ Real.exp (2 * t) * Pup t

/-- Lower bound for `Σ_{p ≤ e^t} p`, `t ≥ 60`. -/
def PSumLow : Prop := ∀ t : ℝ, 60 ≤ t → Real.exp (2 * t) * Plow t ≤ psum (Real.exp t)

end ChenRay.Switched
