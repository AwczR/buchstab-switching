import ChenRay.Labels.Endpoints
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The label density

On the window `(e', e]` of index `i` (with `e = endpoint g i`, `e' = endpoint g (i + 1)`) the
label of index `i` has density

  `ρ_i(t) = c_i / t²`,  `c_i = e' / g i`.

Facts proved here, which are all the Rosser-weight layer uses:

* `integral_density`: `∫_{e'}^{e} ρ_i = 1` (each label is a probability distribution);
* `g_mul_density_le`: `g i · ρ_i(t) ≤ 1 / t` on the window (the first `n - 1` coordinates of a
  tested prefix are dominated by `dt / t`);
* `g_mul_density_div_endpoint`: `g i · (1 / e') · ρ_i(t) = 1 / t²` (the last coordinate is exactly
  the last factor of the continuous integral `T_n`).
-/

namespace ChenRay.Labels

open MeasureTheory intervalIntegral

variable {g : ℕ → ℝ}

/-- The density constant `c_i = endpoint g (i + 1) / g i`. -/
noncomputable def densityConst (g : ℕ → ℝ) (i : ℕ) : ℝ := endpoint g (i + 1) / g i

/-- The label density of index `i` as a function on `ℝ` (only its values on the window matter). -/
noncomputable def density (g : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ := densityConst g i / t ^ 2

theorem densityConst_pos (hg : Admissible g) (i : ℕ) : 0 < densityConst g i :=
  div_pos (endpoint_pos hg (i + 1)) (hg.pos i)

/-- The antiderivative identity `∫_a^b c / t² = c (1/a - 1/b)` for `0 < a ≤ b`. -/
theorem integral_const_div_sq {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, c / t ^ 2 = c * (1 / a - 1 / b) := by
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => -c / t) (c / t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := (ha.trans_le ht.1).ne'
    have h := (hasDerivAt_inv ht0).const_mul (-c)
    convert h using 1
    · ext s; simp [div_eq_mul_inv]
    · field_simp
  have hcont : ContinuousOn (fun t : ℝ => c / t ^ 2) (Set.uIcc a b) := by
    apply continuousOn_const.div (continuousOn_id.pow 2)
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact pow_ne_zero 2 (ha.trans_le ht.1).ne'
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  field_simp
  ring

/-- Each label is a probability distribution on its window. -/
theorem integral_density (hg : Admissible g) (i : ℕ) :
    ∫ t in endpoint g (i + 1)..endpoint g i, density g i t = 1 := by
  have he' := endpoint_pos hg (i + 1)
  have hle := (endpoint_succ_lt hg i).le
  unfold density
  rw [integral_const_div_sq he' hle]
  have hgi := hg.pos i
  have h1 : (1 : ℝ) - g i ≠ 0 := (sub_pos.mpr (hg.lt_one i)).ne'
  have he := endpoint_pos hg i
  unfold densityConst
  simp only [endpoint_succ] at *
  field_simp
  ring

/-- Domination of a non-final coordinate: `g i · ρ_i(t) ≤ 1 / t` on the window. -/
theorem g_mul_density_le (hg : Admissible g) {i : ℕ} {t : ℝ} (ht : t ∈ window g i) :
    g i * density g i t ≤ 1 / t := by
  have he' := endpoint_pos hg (i + 1)
  have htpos : 0 < t := he'.trans ht.1
  have hgi := hg.pos i
  unfold density densityConst
  rw [mul_div_assoc', mul_div_cancel₀ _ hgi.ne', div_le_div_iff₀ (by positivity) htpos]
  nlinarith [ht.1]

/-- The final coordinate: `g i · (1 / endpoint g (i + 1)) · ρ_i(t) = 1 / t²`. -/
theorem g_mul_density_div_endpoint (hg : Admissible g) (i : ℕ) (t : ℝ) :
    g i * (1 / endpoint g (i + 1)) * density g i t = 1 / t ^ 2 := by
  have he' := (endpoint_pos hg (i + 1)).ne'
  have hgi := (hg.pos i).ne'
  unfold density densityConst
  field_simp

end ChenRay.Labels
