import ChenRay.Switched.MassCell

/-!
# An envelope of `cellG` over an interval of `L`

The window and cell edges are affine in `L` up to fixed offsets:
`σp L - ap ≤ tp ≤ σp L - bp`, `σh L + ah ≤ th ≤ σh L + bh`, `κ₁ L ≤ c₁ + d₁`, `c₂ + d₂ ≤ κ₂ L + e₂`.
For `L ∈ [L₀, L₁]`, `cellG_env` bounds `2L · cellG L w c d` by `gEnv`, an expression in the endpoints
only. It uses three facts:
* `Pup t = brU t/(2t) + tail t`, with `brU` antitone and `tail t ≤ 10⁻¹²` for `t ≥ 60`;
* `L/(σL + a)` is monotone in `L`, so its supremum sits at an endpoint;
* the exponents are affine in `L`.
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2.FiniteSlabs
open scoped Classical

noncomputable def brU (t : ℝ) : ℝ := 1 + 1 / (2 * t) + (13 / 20) / t ^ 2

noncomputable def tailP (t : ℝ) : ℝ := t * Real.exp (-t / 2) / 15 + 8000000 * Real.exp (-2 * t)

/-- `τ₀ = 10⁻¹²` bounds `tailP` on `[60, ∞)`. -/
noncomputable def tau0 : ℝ := 1 / 10 ^ 12

lemma Pup_eq (t : ℝ) : Pup t = brU t / (2 * t) + tailP t := by
  unfold Pup brU tailP; ring

lemma brU_anti {t t' : ℝ} (ht : 0 < t) (htt : t ≤ t') : brU t' ≤ brU t := by
  unfold brU
  have h1 : 1 / (2 * t') ≤ 1 / (2 * t) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : (13 / 20) / t' ^ 2 ≤ (13 / 20) / t ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ ht.le htt 2)
  linarith

lemma exp_thirty : (2.7 : ℝ) ^ 30 ≤ Real.exp 30 := by
  have h := Real.exp_one_gt_d9
  calc (2.7 : ℝ) ^ 30 ≤ Real.exp 1 ^ 30 := pow_le_pow_left₀ (by norm_num) (by linarith) 30
    _ = Real.exp 30 := by rw [← Real.exp_nat_mul]; norm_num

lemma tailP_le {t : ℝ} (ht : 60 ≤ t) : tailP t ≤ tau0 := by
  unfold tailP tau0
  have h1 : t * Real.exp (-t / 2) ≤ 60 * Real.exp (-60 / 2) := xexp_anti' (by norm_num) ht
  have e30 := exp_thirty
  have hE : Real.exp (-60 / 2) ≤ 1 / (2.7 : ℝ) ^ 30 := by
    rw [show (-60 / 2 : ℝ) = -30 by norm_num, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) e30
  have h2 : Real.exp (-2 * t) ≤ Real.exp (-60 / 2) ^ 4 := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hE0 : 0 ≤ Real.exp (-60 / 2) := (Real.exp_pos _).le
  have h3 : Real.exp (-60 / 2) ^ 4 ≤ (1 / (2.7 : ℝ) ^ 30) ^ 4 := pow_le_pow_left₀ hE0 hE 4
  have hn : 60 * (1 / (2.7 : ℝ) ^ 30) / 15 + 8000000 * (1 / (2.7 : ℝ) ^ 30) ^ 4 ≤ 1 / 10 ^ 12 := by
    norm_num
  nlinarith

lemma Plow_ge {t tH : ℝ} (ht : 60 ≤ t) (htH : t ≤ tH) :
    (1 + 1 / (2 * tH)) / (2 * tH) - tau0 ≤ Plow t := by
  have hP : Plow t = (1 + 1 / (2 * t) + (1 / 2) / t ^ 2) / (2 * t) - tailP t := by
    unfold Plow tailP; ring
  rw [hP]
  have ht0 : 0 < t := by linarith
  have h1 : 1 / (2 * tH) ≤ 1 / (2 * t) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : (1 + 1 / (2 * tH)) / (2 * tH) ≤ (1 + 1 / (2 * t)) / (2 * t) :=
    div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
  have h3 : (1 + 1 / (2 * t)) / (2 * t) ≤ (1 + 1 / (2 * t) + (1 / 2) / t ^ 2) / (2 * t) :=
    div_le_div_of_nonneg_right (by have : 0 ≤ (1 / 2) / t ^ 2 := by positivity
                                   linarith) (by positivity)
  linarith [tailP_le ht]

/-- `L/(σL + a)` is nondecreasing in `L > 0` for `a ≥ 0`. -/
lemma div_aff_le_up {σ a L L1 : ℝ} (hσ : 0 ≤ σ) (ha : 0 ≤ a) (_hL : 0 < L) (hLL : L ≤ L1)
    (hpos : 0 < σ * L + a) : L / (σ * L + a) ≤ L1 / (σ * L1 + a) := by
  have hpos1 : 0 < σ * L1 + a := by nlinarith
  rw [div_le_div_iff₀ hpos hpos1]; nlinarith

/-- `L/(σL - a)` is nonincreasing in `L` for `a ≥ 0` (on the positive part). -/
lemma div_aff_le_down {σ a L L0 : ℝ} (ha : 0 ≤ a) (hL0 : 0 < L0) (hLL : L0 ≤ L)
    (hpos0 : 0 < σ * L0 - a) : L / (σ * L - a) ≤ L0 / (σ * L0 - a) := by
  have hσ : 0 < σ := by
    by_contra h; push Not at h; nlinarith
  have hpos : 0 < σ * L - a := by nlinarith
  rw [div_le_div_iff₀ hpos hpos0]; nlinarith

/-- Affine functions: value at `L` below the larger endpoint value. -/
lemma aff_le_sup {α β L L0 L1 : ℝ} (h0 : L0 ≤ L) (h1 : L ≤ L1) :
    α * L + β ≤ α * (if 1 ≤ α + 1 then L1 else L0) + β := by
  split_ifs with h
  · have : 0 ≤ α := by linarith
    nlinarith
  · have : α < 0 := by linarith
    nlinarith

lemma aff_ge_inf {α β L L0 L1 : ℝ} (h0 : L0 ≤ L) (h1 : L ≤ L1) :
    α * (if 1 ≤ α + 1 then L0 else L1) + β ≤ α * L + β := by
  split_ifs with h
  · have : 0 ≤ α := by linarith
    nlinarith
  · have : α < 0 := by linarith
    nlinarith

/-- Upper end of `th + ℓ' - L`. -/
noncomputable def gXs (L0 L1 σh bh κ2 e2 : ℝ) : ℝ :=
  (σh + κ2 - 1) * (if 1 ≤ (σh + κ2 - 1) + 1 then L1 else L0) + bh + e2

/-- `f₂(L) = (1 - κ₂) L + Δ - e₂ > 0` on the interval. -/
def gF2ok (κ2 e2 : ℝ) : Prop := κ2 ≤ 1 ∧ e2 < 1 / 1000

/-- Supremum of `L / t'`. -/
noncomputable def gLT (L0 L1 σp σh ap ah κ2 e2 : ℝ) : ℝ :=
  max (L1 / (σh * L1 + ah))
    (if gF2ok κ2 e2 then min (L1 / ((1 - κ2) * L1 + (1 / 1000 - e2))) (L0 / (σp * L0 - ap))
      else L0 / (σp * L0 - ap))

/-- Lower bound of `t'`. -/
noncomputable def gTmin (L0 σp σh ap ah κ2 e2 : ℝ) : ℝ :=
  if gF2ok κ2 e2 then min (σh * L0 + ah) (max ((1 - κ2) * L0 + (1 / 1000 - e2)) (σp * L0 - ap))
    else min (σh * L0 + ah) (σp * L0 - ap)

/-- Lower end of `tp + c₁ + d₁ - L`. -/
noncomputable def gZinf (L0 L1 σp ap κ1 : ℝ) : ℝ :=
  (σp + κ1 - 1) * (if 1 ≤ (σp + κ1 - 1) + 1 then L0 else L1) - ap

/-- Lower bound of `Plow` at `tp ≤ tH`. -/
noncomputable def gPL (tH : ℝ) : ℝ := max 0 ((1 + 1 / (2 * tH)) / (2 * tH) - tau0)

/-- The envelope of `2L · cellG` over `L ∈ [L₀, L₁]`. -/
noncomputable def gEnv (L0 L1 σp σh ap bp ah bh κ1 κ2 e2 : ℝ) : ℝ :=
  if 1 ≤ κ1 + σp ∧ ap + 1 / 1000 ≤ (κ1 + σp - 1) * L0 then 0 else
  max 0 (Real.exp (2 * min (1 / 1000) (gXs L0 L1 σh bh κ2 e2)) *
      (gLT L0 L1 σp σh ap ah κ2 e2 * brU (gTmin L0 σp σh ap ah κ2 e2) + 2 * L1 * tau0) -
    2 * L0 * Real.exp (2 * min 0 (gZinf L0 L1 σp ap κ1)) * gPL (σp * L1 - bp))

lemma gEnv_nonneg (L0 L1 σp σh ap bp ah bh κ1 κ2 e2 : ℝ) :
    0 ≤ gEnv L0 L1 σp σh ap bp ah bh κ1 κ2 e2 := by
  unfold gEnv; split_ifs
  · exact le_rfl
  · exact le_max_left _ _

set_option maxHeartbeats 1000000 in
theorem cellG_env {L L0 L1 σp σh ap bp ah bh κ1 κ2 e2 : ℝ} (w : CoarseWindowU) {c d : ℝ × ℝ}
    (hL0 : 0 < L0) (h0 : L0 ≤ L) (h1 : L ≤ L1) (hσp : 0 ≤ σp) (hσ : σp ≤ σh)
    (hap : 0 ≤ ap) (hah : 0 ≤ ah) (h60 : 60 ≤ σp * L0 - ap)
    (htpLo : σp * L - ap ≤ wTp w) (htpHi : wTp w ≤ σp * L - bp)
    (hthLo : σh * L + ah ≤ wTh w) (hthHi : wTh w ≤ σh * L + bh)
    (hc1 : κ1 * L ≤ c.1 + d.1) (hc2 : c.2 + d.2 ≤ κ2 * L + e2) :
    2 * L * cellG L w c d ≤ gEnv L0 L1 σp σh ap bp ah bh κ1 κ2 e2 := by
  have hL : 0 < L := lt_of_lt_of_le hL0 h0
  have hσh : 0 ≤ σh := hσp.trans hσ
  have hp0 : σp * L0 ≤ σp * L := mul_le_mul_of_nonneg_left h0 hσp
  have hp1 : σp * L ≤ σp * L1 := mul_le_mul_of_nonneg_left h1 hσp
  have hh0 : σh * L0 ≤ σh * L := mul_le_mul_of_nonneg_left h0 hσh
  have hph : σp * L ≤ σh * L := mul_le_mul_of_nonneg_right hσ hL.le
  set tp := wTp w with htp_def
  set th := wTh w with hth_def
  unfold cellG
  split_ifs with hk
  · rw [mul_zero]; exact gEnv_nonneg _ _ _ _ _ _ _ _ _ _ _
  unfold gEnv
  split_ifs with hs
  · exfalso; apply hk
    obtain ⟨hs1, hs2⟩ := hs
    have : (κ1 + σp - 1) * L0 ≤ (κ1 + σp - 1) * L := mul_le_mul_of_nonneg_left h0 (by linarith)
    rw [← htp_def]; linarith
  set xs := gXs L0 L1 σh bh κ2 e2
  set LT := gLT L0 L1 σp σh ap ah κ2 e2
  set Tmin := gTmin L0 σp σh ap ah κ2 e2
  set zinf := gZinf L0 L1 σp ap κ1
  set tH := σp * L1 - bp
  -- the bound on the `G` part
  set ℓ' := min (c.2 + d.2) (1 / 1000 + L - tp)
  set t' := min th (1 / 1000 + L - ℓ')
  have htp60 : 60 ≤ tp := by linarith
  have hth_tp : σp * L - ap ≤ σh * L + ah := by linarith
  have hexpo : 2 * t' + 2 * ℓ' - 2 * L ≤ 2 * min (1 / 1000) xs := by
    have e1 : t' + ℓ' - L = min (th + ℓ' - L) (1 / 1000) := by
      simp only [t']; rcases le_total th (1 / 1000 + L - ℓ') with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]
      · rw [min_eq_right h, min_eq_right (by linarith)]; ring
    have e2' : th + ℓ' - L ≤ xs := by
      have hl : ℓ' ≤ κ2 * L + e2 := (min_le_left _ _).trans hc2
      have := aff_le_sup (α := σh + κ2 - 1) (β := bh + e2) h0 h1
      simp only [xs, gXs]; linarith
    have : t' + ℓ' - L ≤ min (1 / 1000) xs := by
      rw [e1, min_comm (1 / 1000) xs]; exact min_le_min e2' le_rfl
    linarith
  have hDL : max ((1 - κ2) * L + (1 / 1000 - e2)) (σp * L - ap) ≤ 1 / 1000 + L - ℓ' := by
    refine max_le ?_ ?_
    · have : ℓ' ≤ κ2 * L + e2 := (min_le_left _ _).trans hc2
      linarith
    · have : ℓ' ≤ 1 / 1000 + L - tp := min_le_right _ _
      linarith
  have ht'L : min (σh * L + ah) (max ((1 - κ2) * L + (1 / 1000 - e2)) (σp * L - ap)) ≤ t' :=
    min_le_min hthLo hDL
  have hTmin : Tmin ≤ t' := by
    simp only [Tmin, gTmin]
    split_ifs with hf
    · refine le_trans (min_le_min (by linarith) (max_le_max ?_ (by linarith))) ht'L
      have : 0 ≤ 1 - κ2 := by linarith [hf.1]
      have := mul_le_mul_of_nonneg_left h0 this
      linarith
    · refine le_trans ?_ ht'L
      exact min_le_min (by linarith) (le_trans (by linarith) (le_max_right _ _))
  have hTmin60 : 60 ≤ Tmin := by
    simp only [Tmin, gTmin]; split_ifs
    · exact le_min (by linarith [mul_le_mul_of_nonneg_right hσ hL0.le]) (le_trans h60 (le_max_right _ _))
    · exact le_min (by linarith [mul_le_mul_of_nonneg_right hσ hL0.le]) h60
  have ht'60 : 60 ≤ t' := hTmin60.trans hTmin
  have hLT : L / t' ≤ LT := by
    have hpos1 : 0 < σh * L + ah := by linarith
    have hpos3 : 0 < σp * L - ap := by linarith
    have hA : L / (σh * L + ah) ≤ L1 / (σh * L1 + ah) := div_aff_le_up (by linarith) hah hL h1 hpos1
    have hC : L / (σp * L - ap) ≤ L0 / (σp * L0 - ap) := div_aff_le_down hap hL0 h0 (by linarith)
    rcases min_choice (σh * L + ah) (max ((1 - κ2) * L + (1 / 1000 - e2)) (σp * L - ap)) with hm | hm
    · have : L / t' ≤ L / (σh * L + ah) :=
        div_le_div_of_nonneg_left hL.le hpos1 (hm ▸ ht'L)
      exact this.trans (hA.trans (le_max_left _ _))
    · rw [hm] at ht'L
      simp only [LT, gLT]
      refine le_trans ?_ (le_max_right _ _)
      have hB3 : L / t' ≤ L / (σp * L - ap) :=
        div_le_div_of_nonneg_left hL.le hpos3 ((le_max_right _ _).trans ht'L)
      split_ifs with hf
      · refine le_min ?_ (hB3.trans hC)
        have hpos2 : 0 < (1 - κ2) * L + (1 / 1000 - e2) := by
          have : 0 ≤ 1 - κ2 := by linarith [hf.1]
          have := mul_nonneg this hL.le
          linarith [hf.2]
        have hB2 : L / t' ≤ L / ((1 - κ2) * L + (1 / 1000 - e2)) :=
          div_le_div_of_nonneg_left hL.le hpos2 ((le_max_left _ _).trans ht'L)
        exact hB2.trans (div_aff_le_up (by linarith [hf.1]) (by linarith [hf.2]) hL h1 hpos2)
      · exact hB3.trans hC
  have hLT0 : 0 ≤ LT := le_trans (div_nonneg hL.le (by linarith)) hLT
  have hG : 2 * L * Gfun L th ℓ' ≤
      Real.exp (2 * min (1 / 1000) xs) * (LT * brU Tmin + 2 * L1 * tau0) := by
    unfold Gfun
    rw [show min th (1 / 1000 + L - ℓ') = t' from rfl]
    have ht'0 : 0 < t' := by linarith
    have hP : 2 * L * Pup t' ≤ LT * brU Tmin + 2 * L1 * tau0 := by
      rw [Pup_eq]
      have hb : brU t' ≤ brU Tmin := brU_anti (by linarith) hTmin
      have hb0 : 0 ≤ brU t' := by unfold brU; positivity
      have e : 2 * L * (brU t' / (2 * t') + tailP t') = (L / t') * brU t' + 2 * L * tailP t' := by
        field_simp
      rw [e]
      have h3 := mul_le_mul hLT hb hb0 hLT0
      have h4 := mul_le_mul_of_nonneg_left (tailP_le ht'60) (by linarith : (0 : ℝ) ≤ 2 * L)
      have h5 : 2 * L * tau0 ≤ 2 * L1 * tau0 :=
        mul_le_mul_of_nonneg_right (by linarith) (by unfold tau0; norm_num)
      linarith
    have hPp : 0 ≤ 2 * L * Pup t' := by have := Pup_pos ht'0; positivity
    calc 2 * L * (Real.exp (2 * t' + 2 * ℓ' - 2 * L) * Pup t')
        = Real.exp (2 * t' + 2 * ℓ' - 2 * L) * (2 * L * Pup t') := by ring
      _ ≤ Real.exp (2 * min (1 / 1000) xs) * (LT * brU Tmin + 2 * L1 * tau0) :=
        mul_le_mul (Real.exp_le_exp.mpr hexpo) hP hPp (Real.exp_pos _).le
  -- the bound on the subtracted part
  have hS : 2 * L0 * Real.exp (2 * min 0 zinf) * gPL tH ≤
      2 * L * (Real.exp (2 * tp + 2 * (c.1 + d.1) - 2 * L) * max 0 (Plow tp)) := by
    have hz : 2 * min 0 zinf ≤ 2 * tp + 2 * (c.1 + d.1) - 2 * L := by
      have := aff_ge_inf (α := σp + κ1 - 1) (β := -ap) h0 h1
      have : zinf ≤ tp + (c.1 + d.1) - L := by simp only [zinf, gZinf]; nlinarith
      linarith [min_le_right 0 zinf]
    have hPl : gPL tH ≤ max 0 (Plow tp) := by
      refine max_le_max le_rfl (Plow_ge htp60 ?_)
      have : σp * L ≤ σp * L1 := mul_le_mul_of_nonneg_left h1 hσp
      simp only [tH]; linarith
    have hE := Real.exp_le_exp.mpr hz
    have hm0 : 0 ≤ gPL tH := le_max_left _ _
    have h2L : 2 * L0 ≤ 2 * L := by linarith
    calc 2 * L0 * Real.exp (2 * min 0 zinf) * gPL tH
        ≤ 2 * L * Real.exp (2 * tp + 2 * (c.1 + d.1) - 2 * L) * max 0 (Plow tp) := by
          gcongr
      _ = _ := by ring
  rw [mul_max_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ 2 * L), mul_zero, mul_sub]
  exact max_le_max le_rfl (by linarith)

end ChenRay.Switched
