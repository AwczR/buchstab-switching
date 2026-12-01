import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Monotone.Basic

/-!
# The linear sieve functions `F`, `f`

The ray only needs the classical linear-sieve functions through the following properties
(Jurkat–Richert; Iwaniec; Halberstam–Richert, ch. 8), with `A = 2e^γ`:

* `F s = A / s` for `1 ≤ s ≤ 3`, and `f s = 0` for `s ≤ 2`;
* `s F(s) = A + ∫_2^{s-1} f` for `s ≥ 3`, and `s f(s) = ∫_1^{s-1} F` for `s ≥ 2`;
* `F` is nonincreasing and `f` nondecreasing on `[1, ∞)`.

We do not construct `F` and `f`. Every statement downstream is proved for *any* pair satisfying
`LinearSieveFns A F f`, and the external Rosser/Shen–Li mass bound is stated for such a pair.
The constant `A` is kept as a parameter; only rational bounds `A_lo ≤ A ≤ A_hi` are used.
-/

namespace ChenRay.SieveFunctions

open MeasureTheory intervalIntegral

/-- The properties of the linear-sieve functions used by the ray, with `A = 2e^γ`. -/
structure LinearSieveFns (A : ℝ) (F f : ℝ → ℝ) : Prop where
  F_init : ∀ s : ℝ, 1 ≤ s → s ≤ 3 → F s = A / s
  f_init : ∀ s : ℝ, s ≤ 2 → f s = 0
  F_eq : ∀ s : ℝ, 3 ≤ s → s * F s = A + ∫ u in (2 : ℝ)..(s - 1), f u
  f_eq : ∀ s : ℝ, 2 ≤ s → s * f s = ∫ u in (1 : ℝ)..(s - 1), F u
  F_anti : AntitoneOn F (Set.Ici 1)
  f_mono : MonotoneOn f (Set.Ici 1)

end ChenRay.SieveFunctions
