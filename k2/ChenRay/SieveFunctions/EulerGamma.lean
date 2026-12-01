import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bounds for Euler's constant

`0.5767 < γ < 0.5777`, from `H_n - log (n + 1) < γ < H_n - log n` at `n = 2048 = 2^11`
(Mathlib's `eulerMascheroniSeq`, `eulerMascheroniSeq'`), `log 2` to nine digits, and `H_2048`
evaluated by the kernel.
-/

namespace ChenRay.SieveFunctions

open Real

set_option maxRecDepth 100000 in
lemma harmonic_2048_bounds : (8.2020 : ℚ) ≤ harmonic 2048 ∧ harmonic 2048 ≤ (8.2021 : ℚ) := by
  decide +kernel

lemma log_2048 : log (2048 : ℝ) = 11 * log 2 := by
  rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, log_pow]; norm_num

theorem gamma_gt : (0.5767 : ℝ) < eulerMascheroniConstant := by
  refine lt_trans ?_ (eulerMascheroniSeq_lt_eulerMascheroniConstant 2048)
  have hH : (((8.2020 : ℚ)) : ℝ) ≤ (harmonic 2048 : ℝ) := Rat.cast_le.2 harmonic_2048_bounds.1
  have hc : (((8.2020 : ℚ)) : ℝ) = 8.2020 := by norm_num
  have hlog : log (2049 : ℝ) ≤ 11 * log 2 + 1 / 2048 := by
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < 2049 / 2048 by norm_num)
    rw [log_div (by norm_num) (by norm_num), log_2048] at h
    linarith
  have := log_two_lt_d9
  rw [eulerMascheroniSeq]
  generalize (harmonic 2048 : ℝ) = H at hH ⊢
  norm_num at hlog ⊢
  linarith

theorem gamma_lt : eulerMascheroniConstant < (0.5777 : ℝ) := by
  refine lt_of_lt_of_le (eulerMascheroniConstant_lt_eulerMascheroniSeq' 2048) ?_
  have hH : (harmonic 2048 : ℝ) ≤ (((8.2021 : ℚ)) : ℝ) := Rat.cast_le.2 harmonic_2048_bounds.2
  have hc : (((8.2021 : ℚ)) : ℝ) = 8.2021 := by norm_num
  have := log_two_gt_d9
  rw [eulerMascheroniSeq', ite_eq_right_of_eq_false _ _ (by norm_num)]
  generalize (harmonic 2048 : ℝ) = H at hH ⊢
  rw [show ((2048 : ℕ) : ℝ) = 2048 by norm_num, log_2048]
  linarith

end ChenRay.SieveFunctions
