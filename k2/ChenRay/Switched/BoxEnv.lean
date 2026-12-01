import ChenRay.Switched.EnvWin
import ChenRay.Switched.WinNP
import ChenRay.Switched.ExpQ

/-!
# Box bounds for the per-window constants of `swHi`

Each window's `U`-fields move with `log N` over a piece; here the window terms are bounded by
expressions in the ends of boxes `AL ≤ a`, `BL ≤ b ≤ BH` (`a = sLoU/10⁵`, `b = sHiU/10⁵`, and the same for
the `q`, `r` intervals):

* `winH_le`: `winH u v ≤ Lq + (6/25) uL e^{-uL/2}`, `Lq ≥ log(vH/uL)`;
* `winK2_le`, `tfe_le`: the trapezoid envelope `≤ min(W0, 2/(AL ξ), K2B/ξ²)`;
* `envA_le`, `envB_le`, `envExt_le`, `ppTail_le`: the zero sums and the extra terms;
* `winE_le`: monotonicity of the window constant, with `√` bounded through squares.
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs Real Finset

/-- `x e^{-x/2}` is antitone on `[2, ∞)`. -/
lemma xexp_anti {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) : y * exp (-y / 2) ≤ x * exp (-x / 2) := by
  have hx0 : 0 < x := by linarith
  have he := add_one_le_exp ((y - x) / 2)
  have h1 : y ≤ x * exp ((y - x) / 2) := by
    have : y ≤ x * ((y - x) / 2 + 1) := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left he hx0.le)
  calc y * exp (-y / 2) ≤ x * exp ((y - x) / 2) * exp (-y / 2) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = x * exp (-x / 2) := by rw [mul_assoc, ← exp_add]; ring_nf

lemma winH_le {u v uL vH Lq eu : ℝ} (h2 : 2 ≤ uL) (hu : uL ≤ u) (hv : v ≤ vH)
    (hLq : Real.log (vH / uL) ≤ Lq) (hLq0 : 0 ≤ Lq) (heu : exp (-uL / 2) ≤ eu) :
    winH u v ≤ Lq + 6 / 25 * uL * eu := by
  have heu0 : 0 ≤ eu := (exp_pos _).le.trans heu
  have hE : 0 ≤ 6 / 25 * uL * eu := by positivity
  unfold winH
  split_ifs with huv
  · have hu0 : 0 < u := by linarith
    have hlog : Real.log (v / u) ≤ Lq := by
      refine le_trans (Real.log_le_log (div_pos (by linarith) hu0) ?_) hLq
      exact div_le_div₀ (by linarith) hv (by linarith) hu
    have herr : winHErr u v ≤ 6 / 25 * uL * eu := by
      unfold winHErr
      refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      have a1 : u * exp (-u / 2) ≤ uL * exp (-uL / 2) := xexp_anti h2 hu
      have a2 : v * exp (-v / 2) ≤ uL * exp (-uL / 2) := xexp_anti h2 (hu.trans huv)
      have a3 : uL * exp (-uL / 2) ≤ uL * eu := mul_le_mul_of_nonneg_left heu (by linarith)
      have e1 : (3 / 25 : ℝ) * u * exp (-u / 2) + 3 / 25 * v * exp (-v / 2) =
          3 / 25 * (u * exp (-u / 2)) + 3 / 25 * (v * exp (-v / 2)) := by ring
      rw [e1]; nlinarith
    linarith
  · linarith

lemma windowIntegral_le_W0 {a b w AL BH W0 : ℝ} (hw : 0 < w) (hAL : w < AL) (ha : AL ≤ a)
    (hab : a ≤ b) (hb : b ≤ BH) (hW0 : Real.log ((BH + w) / (AL - w)) ≤ W0) :
    windowIntegral a b w w ≤ W0 :=
  (windowIntegral_le_log_ratio hw hw (by linarith) hab).trans
    ((Real.log_le_log (div_pos (by linarith) (by linarith))
      (div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith))).trans hW0)

/-- The box bound for `winK2`. -/
noncomputable def k2Box (AL BL w : ℝ) : ℝ :=
  (1 / (AL - w) + 1 / AL) / w + (1 / BL + 1 / (BL + w)) / w + 2 / (AL * (AL - w)) + 1 / AL ^ 2 +
    2 / BL ^ 2

lemma winK2_le {a b w AL BL : ℝ} (hw : 0 < w) (hAL : w < AL) (ha : AL ≤ a) (hBL : 0 < BL)
    (hb : BL ≤ b) : winK2 a b w ≤ k2Box AL BL w := by
  have hAL0 : 0 < AL := by linarith
  have ha0 : 0 < a := by linarith
  have haw : 0 < a - w := by linarith
  have hALw : 0 < AL - w := by linarith
  have hb0 : 0 < b := by linarith
  have t1 : (1 / (a - w) + 1 / a) / w ≤ (1 / (AL - w) + 1 / AL) / w :=
    div_le_div_of_nonneg_right (add_le_add (one_div_le_one_div_of_le hALw (by linarith))
      (one_div_le_one_div_of_le hAL0 ha)) hw.le
  have t2 : (1 / b + 1 / (b + w)) / w ≤ (1 / BL + 1 / (BL + w)) / w :=
    div_le_div_of_nonneg_right (add_le_add (one_div_le_one_div_of_le hBL hb)
      (one_div_le_one_div_of_le (by linarith) (by linarith))) hw.le
  have t3 : (a - w) * (1 / (a - w) ^ 2 - 1 / a ^ 2) / w ≤ 2 / (AL * (AL - w)) := by
    have e : (a - w) * (1 / (a - w) ^ 2 - 1 / a ^ 2) / w = (2 * a - w) / (a * (a * (a - w))) := by
      field_simp; ring
    rw [e]
    have h1 : (2 * a - w) / (a * (a * (a - w))) ≤ (2 * a) / (a * (a * (a - w))) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : (2 * a) / (a * (a * (a - w))) = 2 / (a * (a - w)) := by field_simp
    have h3 : 2 / (a * (a - w)) ≤ 2 / (AL * (AL - w)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul ha (by linarith) hALw.le ha0.le)
    linarith
  have t4 : 1 / a ^ 2 - 1 / b ^ 2 ≤ 1 / AL ^ 2 := by
    have : 1 / a ^ 2 ≤ 1 / AL ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hAL0.le ha 2)
    have : 0 ≤ 1 / b ^ 2 := by positivity
    linarith
  have t5 : (b + w) * (1 / b ^ 2 - 1 / (b + w) ^ 2) / w ≤ 2 / BL ^ 2 := by
    have e : (b + w) * (1 / b ^ 2 - 1 / (b + w) ^ 2) / w = (2 * b + w) / (b ^ 2 * (b + w)) := by
      field_simp; ring
    rw [e]
    have h1 : (2 * b + w) / (b ^ 2 * (b + w)) ≤ 2 / b ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg b, mul_pos hb0 hw]
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hBL.le hb 2))
  unfold winK2 k2Box
  linarith

lemma tfe_le {a b w ξ : ℝ} (hξ : 0 < ξ) :
    trapezoidFourierEnvelope a b w w ξ ≤
      min (windowIntegral a b w w) (min ((2 / a) / ξ) (winK2 a b w / ξ ^ 2)) := by
  unfold trapezoidFourierEnvelope winK2
  simp only [show ¬ ξ ≤ 0 from not_le.2 hξ, ↓reduceIte]
  exact min_le_left _ _

/-- The per-bin box value `min(W0, 2/(AL ξ), K2B/ξ²)`. -/
noncomputable def binBox (W0 AL K2B ξ : ℝ) : ℝ := min W0 (min (2 / (AL * ξ)) (K2B / ξ ^ 2))

lemma tfe_le_box {a b w AL BL BH W0 K2B ξ : ℝ} (hw : 0 < w) (hAL : w < AL) (ha : AL ≤ a)
    (hab : a ≤ b) (hBL : 0 < BL) (hb : BL ≤ b) (hbH : b ≤ BH)
    (hW0 : Real.log ((BH + w) / (AL - w)) ≤ W0) (hK2 : k2Box AL BL w ≤ K2B) (hξ : 0 < ξ) :
    trapezoidFourierEnvelope a b w w ξ ≤ binBox W0 AL K2B ξ := by
  refine (tfe_le hξ).trans (min_le_min (windowIntegral_le_W0 hw hAL ha hab hbH hW0) (min_le_min ?_ ?_))
  · rw [div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
  · exact div_le_div_of_nonneg_right ((winK2_le hw hAL ha hBL hb).trans hK2) (by positivity)

lemma W0_nonneg {w AL BH W0 : ℝ} (hw : 0 < w) (hAL : w < AL) (hABH : AL ≤ BH)
    (hW0 : Real.log ((BH + w) / (AL - w)) ≤ W0) : 0 ≤ W0 :=
  le_trans (Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))) hW0

lemma cfac_nonneg {α x : ℝ} (hα : 0 < α) : 0 ≤ cfac α x := by unfold cfac; positivity

lemma envA_le {a b w α r ℓ AL BL BH W0 K2B : ℝ} {nb : ℕ} (hw : 0 < w) (hAL : w < AL) (ha : AL ≤ a)
    (hab : a ≤ b) (hBL : 0 < BL) (hb : BL ≤ b) (hbH : b ≤ BH)
    (hW0 : Real.log ((BH + w) / (AL - w)) ≤ W0) (hK2 : k2Box AL BL w ≤ K2B) (hα : 0 < α)
    (hr : 0 < r) (hℓ : 0 < ℓ) (hX : 0 < r + (nb - 1) * ℓ) :
    envA a b w α r ℓ nb ≤ W0 * cfac α r +
      ((List.range nb).map fun (n : ℕ) => 2 * cfac α (ℓ / 2) * binBox W0 AL K2B (r + n * ℓ)).sum +
      (2 * cfac α (ℓ / 2) / ℓ) * K2B / (r + (nb - 1) * ℓ) := by
  unfold envA
  have hc := cfac_nonneg (x := ℓ / 2) hα
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_right (windowIntegral_le_W0 hw hAL ha hab hbH hW0) (cfac_nonneg hα)
  · refine List.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact tfe_le_box hw hAL ha hab hBL hb hbH hW0 hK2 (by positivity)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((winK2_le hw hAL ha hBL hb).trans hK2) (by positivity)) hX.le

lemma envB_le {a b w α r ℓ AL BL BH W0 K2B LX : ℝ} {nb : ℕ} (lam : ℕ → ℝ) (hw : 0 < w) (hAL : w < AL)
    (ha : AL ≤ a) (hab : a ≤ b) (hBL : 0 < BL) (hb : BL ≤ b) (hbH : b ≤ BH)
    (hW0 : Real.log ((BH + w) / (AL - w)) ≤ W0) (hK2 : k2Box AL BL w ≤ K2B) (hα : 0 < α)
    (hr : 0 < r) (hℓ : 0 < ℓ) (hX : 1 ≤ r + (nb - 1) * ℓ)
    (hlam : ∀ n ∈ List.range nb, Real.log (1 + (r + (n + 1 / 2) * ℓ) / 4) ≤ lam n)
    (hLX : Real.log (r + (nb - 1) * ℓ) ≤ LX) :
    envB a b w α r ℓ nb ≤
      ((List.range nb).map fun (n : ℕ) => 2 * cfac α (ℓ / 2) * binBox W0 AL K2B (r + n * ℓ) * lam n).sum +
      (2 * cfac α (ℓ / 2) / ℓ) * K2B *
        ((LX + 1) / (r + (nb - 1) * ℓ) + (1 + ℓ / 2) / (2 * (r + (nb - 1) * ℓ) ^ 2)) := by
  unfold envB
  have hc := cfac_nonneg (x := ℓ / 2) hα
  have hK2B : 0 ≤ K2B := by
    refine le_trans ?_ hK2
    have h1 : 0 < AL - w := by linarith
    have h2 : 0 < AL := by linarith
    have h3 : 0 < BL + w := by linarith
    unfold k2Box
    have := one_div_pos.2 h1; have := one_div_pos.2 h2; have := one_div_pos.2 hBL
    have := one_div_pos.2 h3
    have := div_pos (by norm_num : (0:ℝ) < 2) (mul_pos h2 h1)
    have := one_div_pos.2 (pow_pos h2 2); have := div_pos (by norm_num : (0:ℝ) < 2) (pow_pos hBL 2)
    have := div_pos (add_pos (one_div_pos.2 h1) (one_div_pos.2 h2)) hw
    have := div_pos (add_pos (one_div_pos.2 hBL) (one_div_pos.2 h3)) hw
    linarith
  have hW00 : 0 ≤ W0 := W0_nonneg hw hAL (ha.trans (hab.trans hbH)) hW0
  refine add_le_add ?_ ?_
  · refine List.sum_le_sum fun n hn => ?_
    have hξ : 0 < r + n * ℓ := by positivity
    have hlog0 : 0 ≤ Real.log (1 + (r + (n + 1 / 2) * ℓ) / 4) :=
      Real.log_nonneg (by have : 0 ≤ (r + (n + 1 / 2) * ℓ) / 4 := by positivity
                          linarith)
    have hm0 : 0 ≤ binBox W0 AL K2B (r + n * ℓ) := by
      unfold binBox
      have : 0 < AL := by linarith
      exact le_min hW00 (le_min (by positivity) (by positivity))
    have h1 := tfe_le_box hw hAL ha hab hBL hb hbH hW0 hK2 hξ
    calc 2 * cfac α (ℓ / 2) * trapezoidFourierEnvelope a b w w (r + n * ℓ) *
          Real.log (1 + (r + (n + 1 / 2) * ℓ) / 4)
        ≤ 2 * cfac α (ℓ / 2) * binBox W0 AL K2B (r + n * ℓ) * Real.log (1 + (r + (n + 1 / 2) * ℓ) / 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hlog0
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlam n hn) (by positivity)
  · have hX0 : 0 < r + (nb - 1) * ℓ := by linarith
    have hl0 : 0 ≤ Real.log (r + (nb - 1) * ℓ) := Real.log_nonneg hX
    have hf : 0 ≤ (Real.log (r + (nb - 1) * ℓ) + 1) / (r + (nb - 1) * ℓ) +
        (1 + ℓ / 2) / (2 * (r + (nb - 1) * ℓ) ^ 2) := by positivity
    calc 2 * cfac α (ℓ / 2) / ℓ * winK2 a b w * ((Real.log (r + (nb - 1) * ℓ) + 1) / (r + (nb - 1) * ℓ) +
          (1 + ℓ / 2) / (2 * (r + (nb - 1) * ℓ) ^ 2))
        ≤ 2 * cfac α (ℓ / 2) / ℓ * K2B * ((Real.log (r + (nb - 1) * ℓ) + 1) / (r + (nb - 1) * ℓ) +
          (1 + ℓ / 2) / (2 * (r + (nb - 1) * ℓ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((winK2_le hw hAL ha hBL hb).trans hK2) (by positivity)) hf
      _ ≤ _ := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add (div_le_div_of_nonneg_right (by linarith) hX0.le) le_rfl) (by positivity)

/-- `ppTail lo ≤ 6 e^{-lo/6} + 4/2⁵⁰`. -/
lemma ppTail_le {lo : ℝ} (hlo : 0 ≤ lo) : ppTail lo ≤ 6 * exp (-lo / 6) + 4 / 2 ^ 50 := by
  unfold ppTail
  have hterm : ∀ k ∈ Finset.Icc (3 : ℕ) 100, ppTerm lo k ≤ (1 / ((k : ℝ) - 2)) * exp (-lo / 6) := by
    intro k hk
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.1 hk).1
    have hk0 : (0 : ℝ) < k := by linarith
    set E := exp (lo / k) with hE
    have hE0 : 0 < E := exp_pos _
    have hX : E ≤ max 2 E := le_max_right _ _
    have h1 : max 2 E ^ (-((k : ℝ) / 2)) ≤ exp (-lo / 6) := by
      refine (Real.rpow_le_rpow_of_nonpos hE0 hX (by linarith)).trans ?_
      rw [hE, ← Real.exp_mul]
      apply exp_le_exp.2
      rw [show lo / k * -((k : ℝ) / 2) = -lo / 2 by field_simp]
      linarith
    have h2 : max 2 E ^ (1 - (k : ℝ) / 2) ≤ exp (-lo / 6) := by
      refine (Real.rpow_le_rpow_of_nonpos hE0 hX (by linarith)).trans ?_
      rw [hE, ← Real.exp_mul]
      apply exp_le_exp.2
      have : lo / k ≤ lo / 3 := div_le_div_of_nonneg_left hlo (by norm_num) hk3
      rw [show lo / k * (1 - (k : ℝ) / 2) = lo / k - lo / 2 by field_simp]
      linarith
    unfold ppTerm
    rw [← hE]
    have hk2 : (0 : ℝ) < (k : ℝ) / 2 - 1 := by linarith
    have hk2' : (k : ℝ) - 2 ≠ 0 := by linarith
    have hk2'' : (k : ℝ) / 2 - 1 ≠ 0 := by linarith
    have e : (1 / (k : ℝ)) * (exp (-lo / 6) + exp (-lo / 6) / ((k : ℝ) / 2 - 1)) =
        (1 / ((k : ℝ) - 2)) * exp (-lo / 6) := by
      field_simp; ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left (add_le_add h1 (div_le_div_of_nonneg_right h2 hk2.le)) (by positivity)
  have hsum : ∑ k ∈ Finset.Icc (3 : ℕ) 100, (1 / ((k : ℝ) - 2)) ≤ 6 := by
    have hq : (∑ k ∈ Finset.Icc (3 : ℕ) 100, (1 / ((k : ℚ) - 2))) ≤ 6 := by decide +kernel
    have := (Rat.cast_le (K := ℝ)).2 hq
    push_cast [Rat.cast_sum] at this
    exact this
  have h3 := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul] at h3
  have h4 : (∑ k ∈ Finset.Icc (3 : ℕ) 100, (1 / ((k : ℝ) - 2))) * exp (-lo / 6) ≤ 6 * exp (-lo / 6) :=
    mul_le_mul_of_nonneg_right hsum (exp_pos _).le
  linarith

lemma envExt_le {a b w bCell AL BH W0 bC ex ex2 ex6 : ℝ} (hw : 0 < w) (hAL4 : 4 ≤ AL - w)
    (ha : AL ≤ a) (hab : a ≤ b) (hbH : b ≤ BH) (hW0 : Real.log ((BH + w) / (AL - w)) ≤ W0)
    (hb0 : 0 ≤ bCell) (hbC : bCell ≤ bC) (hex : exp (-(AL - w) / 2) ≤ ex) (hex4 : ex ^ 4 < 1)
    (hex2 : exp (-(AL - w) / 4) ≤ ex2) (hex6 : exp (-(AL - w) / 6) ≤ ex6) :
    envExt a b w bCell ≤ W0 * (ex / (1 - ex ^ 4)) + bC * (ex / (AL - w)) +
      1 / 2 * (W0 + 6 / 25 * ((AL - w) / 2) * ex2) + (6 * ex6 + 4 / 2 ^ 50) := by
  have hAL : w < AL := by linarith
  have hlo : AL - w ≤ a - w := by linarith
  have hlo0 : 0 < a - w := by linarith
  have hW00 : 0 ≤ W0 := W0_nonneg hw hAL (ha.trans (hab.trans hbH)) hW0
  have hE : exp (-(a - w) / 2) ≤ ex :=
    (exp_le_exp.2 (by linarith)).trans hex
  have hE0 : 0 < exp (-(a - w) / 2) := exp_pos _
  have hE4 : exp (-2 * (a - w)) = exp (-(a - w) / 2) ^ 4 := by
    rw [← exp_nat_mul]; ring_nf
  unfold envExt
  have t1 : windowIntegral a b w w * (exp (-(a - w) / 2) / (1 - exp (-2 * (a - w)))) ≤
      W0 * (ex / (1 - ex ^ 4)) := by
    have hd : exp (-(a - w) / 2) ^ 4 ≤ ex ^ 4 := pow_le_pow_left₀ hE0.le hE 4
    have hden : 0 < 1 - exp (-2 * (a - w)) := by rw [hE4]; linarith
    have hf : exp (-(a - w) / 2) / (1 - exp (-2 * (a - w))) ≤ ex / (1 - ex ^ 4) :=
      div_le_div₀ (hE0.le.trans hE) hE (by linarith) (by rw [hE4]; linarith)
    have hf0 : 0 ≤ exp (-(a - w) / 2) / (1 - exp (-2 * (a - w))) := div_nonneg hE0.le hden.le
    calc windowIntegral a b w w * (exp (-(a - w) / 2) / (1 - exp (-2 * (a - w))))
        ≤ W0 * (exp (-(a - w) / 2) / (1 - exp (-2 * (a - w)))) :=
          mul_le_mul_of_nonneg_right (windowIntegral_le_W0 hw hAL ha hab hbH hW0) hf0
      _ ≤ _ := mul_le_mul_of_nonneg_left hf hW00
  have t2 : bCell * (exp (-(a - w) / 2) / (a - w)) ≤ bC * (ex / (AL - w)) :=
    mul_le_mul hbC (div_le_div₀ (hE0.le.trans hE) hE (by linarith) hlo) (div_nonneg hE0.le hlo0.le)
      (hb0.trans hbC)
  have t3 : sqH ((a - w) / 2) ((b + w) / 2) ≤ W0 + 6 / 25 * ((AL - w) / 2) * ex2 := by
    unfold sqH
    have hu2 : (2 : ℝ) ≤ (AL - w) / 2 := by linarith
    have hl : Real.log (((b + w) / 2) / ((a - w) / 2)) ≤ W0 := by
      refine le_trans (Real.log_le_log (div_pos (by linarith) (by linarith)) ?_) hW0
      rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    have a1 : (a - w) / 2 * exp (-((a - w) / 2) / 2) ≤ (AL - w) / 2 * exp (-((AL - w) / 2) / 2) :=
      xexp_anti hu2 (by linarith)
    have a2 : (b + w) / 2 * exp (-((b + w) / 2) / 2) ≤ (AL - w) / 2 * exp (-((AL - w) / 2) / 2) :=
      xexp_anti hu2 (by linarith)
    have a3 : exp (-((AL - w) / 2) / 2) ≤ ex2 := by
      rw [show -((AL - w) / 2) / 2 = -(AL - w) / 4 by ring]; exact hex2
    have a4 := mul_le_mul_of_nonneg_left a3 (by linarith : (0 : ℝ) ≤ (AL - w) / 2)
    have hm := min_le_left ((3 / 25 : ℝ) * ((a - w) / 2) * exp (-((a - w) / 2) / 2) +
      (3 / 25 : ℝ) * ((b + w) / 2) * exp (-((b + w) / 2) / 2))
      ((1 / 25 : ℝ) * ((a - w) / 2 * exp (-((a - w) / 2) / 2) + (b + w) / 2 * exp (-((b + w) / 2) / 2) +
        ((b + w) / 2 - (a - w) / 2) * ((a - w) / 2 + 1) * exp (-((a - w) / 2) / 2)))
    nlinarith
  have t4 : ppTail (a - w) ≤ 6 * ex6 + 4 / 2 ^ 50 := by
    refine (ppTail_le hlo0.le).trans ?_
    have : exp (-(a - w) / 6) ≤ ex6 := (exp_le_exp.2 (by linarith)).trans hex6
    linarith
  linarith

/-- **Monotonicity of the window constant**, `√` bounded through squares. -/
lemma winE_le {HQ qHi HR rHi cE sE M0 MH M1 INFL q0 qh r0 rh C S M0' MH' M1' I' K0 K1 Sc P : ℝ}
    (hq0 : HQ ≤ q0 * q0) (hq00 : 0 ≤ q0) (hqh : HQ * qHi / 2 ≤ qh * qh) (hqh0 : 0 ≤ qh)
    (hr0 : HR ≤ r0 * r0) (hr00 : 0 ≤ r0) (hrh : HR * rHi / 2 ≤ rh * rh) (hrh0 : 0 ≤ rh)
    (hc : 0 ≤ cE) (hC : cE ≤ C) (hs : 0 ≤ sE) (hS : sE ≤ S)
    (hM0 : 0 ≤ M0) (hM0' : M0 ≤ M0') (hMH : 0 ≤ MH) (hMH' : MH ≤ MH') (hM1 : 0 ≤ M1) (hM1' : M1 ≤ M1')
    (hI : 0 ≤ INFL) (hI' : INFL ≤ I') (hK0 : km0 ≤ K0) (hK1 : km1 ≤ K1)
    (hSc : exp (3 * (1 / 1000) / 2) ≤ Sc) (hP : 1 / π ≤ P) :
    winE HQ qHi HR rHi cE sE sE M0 MH M1 INFL ≤
      ((K0 * C + K1 * S) * (q0 * r0 * M0' + (qh * r0 + q0 * rh) * MH' + qh * rh * M1') +
        K0 * S * (I' * (q0 * r0 * M0' + (qh * r0 + q0 * rh) * MH' + qh * rh * M1'))) * Sc * P := by
  have k0 : 0 ≤ km0 := by
    unfold km0; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2 / (1 / 1000)); linarith
  have k1 : 0 ≤ km1 := by
    unfold km1
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2 / (1 / 1000))
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)
    have : (0 : ℝ) ≤ 1 - 1 / (2 / (1 / 1000)) := by norm_num
    positivity
  have sq0 := sqrt_le_of hq00 hq0
  have sqh := sqrt_le_of hqh0 hqh
  have sr0 := sqrt_le_of hr00 hr0
  have srh := sqrt_le_of hrh0 hrh
  set m := Real.sqrt HQ * Real.sqrt HR * M0 + (Real.sqrt (HQ * qHi / 2) * Real.sqrt HR +
    Real.sqrt HQ * Real.sqrt (HR * rHi / 2)) * MH + Real.sqrt (HQ * qHi / 2) * Real.sqrt (HR * rHi / 2) * M1
  set m' := q0 * r0 * M0' + (qh * r0 + q0 * rh) * MH' + qh * rh * M1'
  have hm0 : 0 ≤ m := by
    have := Real.sqrt_nonneg HQ; have := Real.sqrt_nonneg HR; have := Real.sqrt_nonneg (HQ * qHi / 2)
    have := Real.sqrt_nonneg (HR * rHi / 2)
    simp only [m]
    apply add_nonneg (add_nonneg (mul_nonneg (mul_nonneg ‹_› ‹_›) hM0) (mul_nonneg ?_ hMH)) ?_
    · exact add_nonneg (mul_nonneg ‹0 ≤ Real.sqrt (HQ * qHi / 2)› ‹0 ≤ Real.sqrt HR›)
        (mul_nonneg ‹0 ≤ Real.sqrt HQ› ‹0 ≤ Real.sqrt (HR * rHi / 2)›)
    · exact mul_nonneg (mul_nonneg ‹0 ≤ Real.sqrt (HQ * qHi / 2)› ‹0 ≤ Real.sqrt (HR * rHi / 2)›) hM1
  have hm : m ≤ m' := by
    have a1 : Real.sqrt HQ * Real.sqrt HR * M0 ≤ q0 * r0 * M0' :=
      mul_le_mul (mul_le_mul sq0 sr0 (Real.sqrt_nonneg _) hq00) hM0' hM0 (mul_nonneg hq00 hr00)
    have a2 : (Real.sqrt (HQ * qHi / 2) * Real.sqrt HR + Real.sqrt HQ * Real.sqrt (HR * rHi / 2)) * MH ≤
        (qh * r0 + q0 * rh) * MH' :=
      mul_le_mul (add_le_add (mul_le_mul sqh sr0 (Real.sqrt_nonneg _) hqh0)
        (mul_le_mul sq0 srh (Real.sqrt_nonneg _) hq00)) hMH' hMH
        (add_nonneg (mul_nonneg hqh0 hr00) (mul_nonneg hq00 hrh0))
    have a3 : Real.sqrt (HQ * qHi / 2) * Real.sqrt (HR * rHi / 2) * M1 ≤ qh * rh * M1' :=
      mul_le_mul (mul_le_mul sqh srh (Real.sqrt_nonneg _) hqh0) hM1' hM1 (mul_nonneg hqh0 hrh0)
    linarith
  have hS0 : 0 ≤ S := hs.trans hS
  have hC0 : 0 ≤ C := hc.trans hC
  have hSc0 : 0 ≤ exp (3 * (1 / 1000) / 2) := (exp_pos _).le
  have hpi : 0 < π := Real.pi_pos
  unfold winE singleEnvReal
  show ((km0 * cE + km1 * sE) * m + km0 * sE * (INFL * m)) * exp (3 * (1 / 1000) / 2) / π ≤ _
  rw [div_eq_mul_one_div _ π]
  have hK00 : 0 ≤ K0 := k0.trans hK0
  have hK10 : 0 ≤ K1 := k1.trans hK1
  have hm'0 : 0 ≤ m' := hm0.trans hm
  have b1 : (km0 * cE + km1 * sE) * m ≤ (K0 * C + K1 * S) * m' :=
    mul_le_mul (add_le_add (mul_le_mul hK0 hC hc hK00) (mul_le_mul hK1 hS hs hK10))
      hm hm0 (add_nonneg (mul_nonneg hK00 hC0) (mul_nonneg hK10 hS0))
  have b2 : km0 * sE * (INFL * m) ≤ K0 * S * (I' * m') :=
    mul_le_mul (mul_le_mul hK0 hS hs hK00) (mul_le_mul hI' hm hm0 (hI.trans hI'))
      (mul_nonneg hI hm0) (mul_nonneg hK00 hS0)
  have hX0 : 0 ≤ (km0 * cE + km1 * sE) * m + km0 * sE * (INFL * m) :=
    add_nonneg (mul_nonneg (add_nonneg (mul_nonneg k0 hc) (mul_nonneg k1 hs)) hm0)
      (mul_nonneg (mul_nonneg k0 hs) (mul_nonneg hI hm0))
  have hX0' : 0 ≤ (K0 * C + K1 * S) * m' + K0 * S * (I' * m') :=
    add_nonneg (mul_nonneg (add_nonneg (mul_nonneg hK00 hC0) (mul_nonneg hK10 hS0)) hm'0)
      (mul_nonneg (mul_nonneg hK00 hS0) (mul_nonneg (hI.trans hI') hm'0))
  exact mul_le_mul (mul_le_mul (add_le_add b1 b2) hSc hSc0 hX0') hP
    (one_div_nonneg.2 hpi.le) (mul_nonneg hX0' (hSc0.trans hSc))

end ChenRay.Switched
