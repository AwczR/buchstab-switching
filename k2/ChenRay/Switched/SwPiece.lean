import ChenRay.Switched.SwBoxSound

/-!
# Real lemmas for the rational switched constant of a piece

`log_ceil_sub_ge` (the level `Zc = ⌈e^x⌉ - 1` has `log Zc ≥ x - 10⁻⁶`) and `rv_le` (the ratio factor
`RVexpr` by box ends), used by `piece_sound` for the piece constant `SwPieceQ.val` of `SwDefs`.
-/

namespace ChenRay.Switched

open ChenRay.Rosser ChenRay.Support ChenRay.Errors ChenRay.Labels BuchstabSwitchingK2
  BuchstabSwitchingK2.FiniteSlabs Real Fx

/-- `log(⌈e^x⌉ - 1) ≥ x - 10⁻⁶` for `x ≥ 20`. -/
lemma log_ceil_sub_ge {x : ℝ} (hx : 20 ≤ x) :
    x - 1 / 1000000 ≤ Real.log (((⌈exp x⌉₊ - 1 : ℕ) : ℝ)) := by
  have he : (0 : ℝ) < exp x := exp_pos x
  have h2 : 1 ≤ ⌈exp x⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have hge : exp x - 1 ≤ (((⌈exp x⌉₊ - 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub h2, Nat.cast_one]; linarith [Nat.le_ceil (exp x)]
  have hbig : (2000000 : ℝ) ≤ exp x := by
    have h7 : (1000 : ℝ) ≤ exp 7 := by
      have h4 : exp 7 = exp 1 ^ 7 := by rw [← exp_nat_mul]; norm_num
      have h5 := Real.exp_one_gt_d9
      rw [h4]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h5.le 7)
    have : exp 14 = exp 7 * exp 7 := by rw [← exp_add]; norm_num
    have : (1000000 : ℝ) ≤ exp 14 := by nlinarith
    have : exp 14 * 2 ≤ exp x := by
      have h3 : (2 : ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith
      calc exp 14 * 2 ≤ exp 14 * exp 1 := by gcongr
        _ = exp 15 := by rw [← exp_add]; norm_num
        _ ≤ exp x := exp_le_exp.2 (by linarith)
    nlinarith
  have hd : exp (x - 1 / 1000000) ≤ exp x - 1 := by
    rw [exp_sub]
    have h1 : 1 + 1 / 1000000 ≤ exp (1 / 1000000 : ℝ) := by
      have := add_one_le_exp (1 / 1000000 : ℝ); linarith
    have hp : (0 : ℝ) < exp (1 / 1000000) := exp_pos _
    rw [div_le_iff₀ hp]
    nlinarith
  have hpos : (0 : ℝ) < exp x - 1 := by linarith
  calc x - 1 / 1000000 = Real.log (exp (x - 1 / 1000000)) := (log_exp _).symm
    _ ≤ Real.log (exp x - 1) := log_le_log (exp_pos _) hd
    _ ≤ _ := log_le_log hpos hge

/-- The ratio factor `RVexpr` by box ends. -/
lemma rv_le {lz ls b uL uH vH R eu h1 h2 : ℝ} (huL : 0 < uL) (hu1 : uL ≤ lz) (hu2 : lz ≤ uH)
    (hls : 0 < ls) (hv : ls ≤ vH) (hR : lz / ls ≤ R) (heu : exp (-uL / 2) ≤ eu) (heu1 : 2 * eu ^ 2 < 1)
    (hb : 0 ≤ b)
    (hh1 : 199 / 5000 * (3 * uH + 6) * eu + 6 * eu ^ 2 / uL + 148 / 1000 * eu +
      2 * (10 + vH / 3) * eu ^ 2 ≤ h1)
    (hh2 : b / uL * (eu ^ 2 / (1 - 2 * eu ^ 2)) ≤ h2) :
    RVexpr lz ls b ≤ R * exp h1 * exp h2 := by
  have hlz : 0 < lz := by linarith
  have hA : exp (-(lz / 2)) ≤ eu :=
    (exp_le_exp.2 (show -(lz / 2) ≤ -uL / 2 by linarith)).trans heu
  have hA0 : 0 < exp (-(lz / 2)) := exp_pos _
  have heu0 : 0 ≤ eu := hA0.le.trans hA
  have hB : exp (-lz) = exp (-(lz / 2)) ^ 2 := by rw [← exp_nat_mul]; ring_nf
  have hB' : exp (-lz) ≤ eu ^ 2 := by rw [hB]; exact pow_le_pow_left₀ hA0.le hA 2
  have hB0 : 0 < exp (-lz) := exp_pos _
  have hH : harmErrLo lz ls ≤ h1 := by
    unfold harmErrLo harmErrHi
    have t1 : (3 * lz + 6) * exp (-(lz / 2)) ≤ (3 * uH + 6) * eu :=
      mul_le_mul (by linarith) hA hA0.le (by linarith)
    have t2 : 0 ≤ (ls + 6) * exp (-(ls / 2)) := mul_nonneg (by linarith) (exp_pos _).le
    have t3 : 6 / (lz * exp lz) ≤ 6 * eu ^ 2 / uL := by
      have e : 6 / (lz * exp lz) = 6 * exp (-lz) / lz := by
        rw [exp_neg]; field_simp
      rw [e]
      exact div_le_div₀ (by positivity) (by linarith) huL hu1
    have t4 : 0 ≤ exp (-(ls / 2)) := (exp_pos _).le
    have t5 : 2 * (10 + ls / 3) * exp (-lz) ≤ 2 * (10 + vH / 3) * eu ^ 2 :=
      mul_le_mul (by linarith) hB' hB0.le (by linarith)
    nlinarith
  have hG : b / lz * (exp (-lz) / (1 - 2 * exp (-lz))) ≤ h2 := by
    refine le_trans ?_ hh2
    have hd : 0 < 1 - 2 * exp (-lz) := by linarith
    exact mul_le_mul (div_le_div_of_nonneg_left hb huL hu1)
      (div_le_div₀ (by positivity) hB' (by linarith) (by linarith)) (by positivity) (by positivity)
  unfold RVexpr
  have e : exp (-(Real.log (ls / lz) - harmErrLo lz ls)) = lz / ls * exp (harmErrLo lz ls) := by
    rw [neg_sub, exp_sub, exp_log (div_pos hls hlz)]
    field_simp
  rw [e]
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  calc lz / ls * exp (harmErrLo lz ls) * exp (b / lz * (exp (-lz) / (1 - 2 * exp (-lz))))
      ≤ R * exp h1 * exp h2 := mul_le_mul (mul_le_mul hR (exp_le_exp.2 hH) (exp_pos _).le hR0)
        (exp_le_exp.2 hG) (exp_pos _).le (by positivity)

end ChenRay.Switched
