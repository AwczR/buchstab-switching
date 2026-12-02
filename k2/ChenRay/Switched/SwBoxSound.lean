import ChenRay.Switched.SwQ

/-!
# Soundness of the rational window constant

`box_sound`: for every window `w` in a box `B` passing `boxChk`, the window term of `swHiN` (with
`r = 1/2`, `ℓ = 1`, `nb = 256`) is at most `boxQ B wt ..`.
-/

namespace ChenRay.Switched

open ChenRay.Support BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs Real

lemma eLo_le {t : ℚ} (ht : 0 ≤ t) : (eLo t : ℝ) ≤ exp (t : ℝ) := expLoQ_le ht 8 14 80

lemma le_eUp {t : ℚ} (ht : 0 ≤ t) (h : t ≤ 4096) : exp (t : ℝ) ≤ (eUp t : ℝ) :=
  le_expUpQ ht (by norm_num; exact h) (by norm_num) 80

lemma eNeg_le {t : ℚ} (ht : 0 ≤ t) (hp : 0 < eLo t) : exp (-(t : ℝ)) ≤ (eNeg t : ℝ) :=
  exp_neg_le (k := 8) (N := 14) (p := 80) ht hp

lemma eNeg_pos {t : ℚ} (hp : 0 < eLo t) : 0 < eNeg t := by unfold eNeg; positivity

lemma log_le_eLo {x : ℝ} (hx : 0 < x) {l : ℚ} (hl : 0 ≤ l) (h : x ≤ (eLo l : ℝ)) : Real.log x ≤ l :=
  log_le_of_expLoQ hx hl h

lemma U_cast (n : ℕ) : ((U n : ℚ) : ℝ) = (n : ℝ) / 100000 := by simp [U]

lemma sqU_nonneg (x : ℚ) : 0 ≤ sqU x := by unfold sqU; positivity

lemma constChk_parts :
    (∀ n ∈ List.range 256, 0 ≤ lamQ n ∧ ((n : ℚ) + 5) / 4 ≤ eLo (lamQ n)) ∧ 0 ≤ LXq ∧
      (511 : ℚ) / 2 ≤ eLo LXq ∧ 0 ≤ lam2000 ∧ (2000 : ℚ) ≤ eLo lam2000 ∧ 0 ≤ lam5 ∧ (5 : ℚ) ≤ eLo lam5 := by
  have h := constChk_ok
  simp only [constChk, lamChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

lemma lam_le {n : ℕ} (hn : n ∈ List.range 256) :
    Real.log (1 + ((1 : ℝ) / 2 + (n + 1 / 2) * 1) / 4) ≤ (lamQ n : ℝ) := by
  obtain ⟨h0, h1⟩ := constChk_parts.1 n hn
  refine log_le_eLo (by positivity) h0 ?_
  have : ((((n : ℚ) + 5) / 4 : ℚ) : ℝ) ≤ (eLo (lamQ n) : ℝ) := by exact_mod_cast h1
  push_cast at this
  linarith

lemma LX_le : Real.log ((1 : ℝ) / 2 + ((256 : ℕ) - 1) * 1) ≤ (LXq : ℝ) := by
  obtain ⟨-, h0, h1, -⟩ := constChk_parts
  refine log_le_eLo (by norm_num) h0 ?_
  have : (((511 : ℚ) / 2 : ℚ) : ℝ) ≤ (eLo LXq : ℝ) := by exact_mod_cast h1
  push_cast at this ⊢
  linarith

lemma log2000_le : Real.log (2 / (1 / 1000)) ≤ (lam2000 : ℝ) := by
  obtain ⟨-, -, -, h0, h1, -⟩ := constChk_parts
  refine log_le_eLo (by norm_num) h0 ?_
  have : (((2000 : ℚ)) : ℝ) ≤ (eLo lam2000 : ℝ) := by exact_mod_cast h1
  push_cast at this ⊢
  linarith

lemma log5_le : Real.log 5 ≤ (lam5 : ℝ) := by
  obtain ⟨-, -, -, -, -, h0, h1⟩ := constChk_parts
  refine log_le_eLo (by norm_num) h0 ?_
  have : (((5 : ℚ)) : ℝ) ≤ (eLo lam5 : ℝ) := by exact_mod_cast h1
  push_cast at this
  exact this

lemma km0_le : km0 ≤ (K0q : ℝ) := by
  unfold km0 K0q; push_cast; linarith [log2000_le]

lemma km1_le : km1 ≤ (K1q : ℝ) := by
  have h0 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2 / (1 / 1000))
  have h1 := log2000_le
  have h2 := log5_le
  have hsq : Real.log (2 / (1 / 1000)) ^ 2 ≤ (lam2000 : ℝ) ^ 2 := pow_le_pow_left₀ h0 h1 2
  unfold km1 K1q; push_cast
  have : (1 : ℝ) / (2 / (1 / 1000)) = 1 / 2000 := by norm_num
  rw [this]
  linarith

lemma sc_le : exp (3 * (1 / 1000) / 2) ≤ (Scq : ℝ) := by
  have := le_eUp (t := 3 / 2000) (by norm_num) (by norm_num)
  unfold Scq; push_cast at this ⊢
  convert this using 2; norm_num

lemma pinv_le : 1 / π ≤ (Pq : ℝ) := by
  have := Real.pi_gt_d6
  unfold Pq; push_cast
  rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]
  linarith

lemma sum_le_rup (f : ℕ → ℝ) (q : ℕ → ℚ) (hf : ∀ n, f n = q n) (m : ℕ) :
    ((List.range m).map f).sum ≤ ((((List.range m).map fun n => rup 64 (q n)).sum : ℚ) : ℝ) := by
  rw [Rat.cast_list_sum, List.map_map]
  refine List.sum_le_sum fun n _ => ?_
  simp only [Function.comp, hf]
  exact_mod_cast le_rup 64 (q n)

/-- `winH` of a box's interval. -/
lemma winH_box {lo hi : ℕ} {uL vH : ℕ} {L : ℚ} (h2 : 200000 ≤ uL) (huv : uL ≤ vH) (hlo : uL ≤ lo) (hhi : hi ≤ vH)
    (hL0 : 0 ≤ L) (hL : U vH / U uL ≤ eLo L) (hp : 0 < eLo (U uL / 2)) :
    winH ((lo : ℝ) / 100000) ((hi : ℝ) / 100000) ≤ ((L + 6 / 25 * U uL * eNeg (U uL / 2) : ℚ) : ℝ) := by
  have hu2 : (2 : ℝ) ≤ (U uL : ℝ) := by
    rw [U_cast]; have : (200000 : ℝ) ≤ uL := by exact_mod_cast h2
    linarith
  have hu : (U uL : ℝ) ≤ (lo : ℝ) / 100000 := by
    rw [U_cast]; exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) (by norm_num)
  have hv : (hi : ℝ) / 100000 ≤ (U vH : ℝ) := by
    rw [U_cast]; exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) (by norm_num)
  have hlog : Real.log ((U vH : ℝ) / (U uL : ℝ)) ≤ L := by
    have hv0 : (0 : ℝ) < (U vH : ℝ) := by
      rw [U_cast]; have : (200000 : ℝ) ≤ vH := by exact_mod_cast h2.trans huv
      positivity
    refine log_le_eLo (div_pos hv0 (by linarith)) hL0 ?_
    have : ((U vH / U uL : ℚ) : ℝ) ≤ (eLo L : ℝ) := by exact_mod_cast hL
    push_cast at this; exact this
  have heu : exp (-(U uL : ℝ) / 2) ≤ (eNeg (U uL / 2) : ℝ) := by
    have := eNeg_le (t := U uL / 2) (by have : (0 : ℚ) ≤ U uL := by unfold U; positivity
                                        positivity) hp
    push_cast at this
    rwa [neg_div]
  have h := winH_le hu2 hu hv hlog (by exact_mod_cast hL0) heu
  push_cast
  exact h

set_option maxRecDepth 20000 in
/-- **The rational window constant majorises the window term.** -/
theorem box_sound {B : WBox} {wt : ℚ × ℚ × ℚ} {bC : ℚ} (hB : boxChk B wt bC = true)
    {w : CoarseWindowU} (hw : InBox w B) {bCell : ℝ} (hb0 : 0 ≤ bCell) (hbC : bCell ≤ bC)
    {M0 MH M1 I : ℝ} {M0q MHq M1q Iq : ℚ} (hM0 : 0 ≤ M0) (hM0' : M0 ≤ M0q) (hMH : 0 ≤ MH)
    (hMH' : MH ≤ MHq) (hM1 : 0 ≤ M1) (hM1' : M1 ≤ M1q) (hI : 0 ≤ I) (hI' : I ≤ Iq) :
    1 / (w.facDen : ℝ) * winE (winH ((w.qLoU : ℝ) / 100000) ((w.qHiU : ℝ) / 100000))
      (exp ((w.qHiU : ℝ) / 100000)) (winH ((w.rLoU : ℝ) / 100000) ((w.rHiU : ℝ) / 100000))
      (exp ((w.rHiU : ℝ) / 100000)) (envC w bCell (1 / 2) 1 256) (envS w (1 / 2) 1 256)
      (envS w (1 / 2) 1 256) M0 MH M1 I ≤ (boxQ B wt M0q MHq M1q Iq bC : ℝ) := by
  simp only [boxChk, decide_eq_true_eq] at hB
  obtain ⟨hfd, hq2, hr2, hqH, hrH, hquv, hruv, hLq0, hLr0, hW00, hpq, hpr, hLq, hLr, hsq0, hsqh, hsr0, hsrh,
    hsL, hsab, hW0, hp2, hp4, hp6, hex4, hA0, hC0, hbC0⟩ := hB
  obtain ⟨hfd', ⟨hq1, hq1'⟩, ⟨hqh1, hqh2⟩, ⟨hr1, hr1'⟩, ⟨hrh1, hrh2⟩, ⟨hs1, hs1'⟩, ⟨hsh1, hsh2⟩⟩ := hw
  set Lq := wt.1
  set Lr := wt.2.1
  set W0 := wt.2.2
  -- the q and r factors
  have HQ := winH_box hq2 hquv hq1 hqh2 hLq0 hLq hpq
  have HR := winH_box hr2 hruv hr1 hrh2 hLr0 hLr hpr
  have hhq : (hqQ B Lq : ℝ) = ((Lq + 6 / 25 * U B.qL.1 * eNeg (U B.qL.1 / 2) : ℚ) : ℝ) := rfl
  have hhr : (hrQ B Lr : ℝ) = ((Lr + 6 / 25 * U B.rL.1 * eNeg (U B.rL.1 / 2) : ℚ) : ℝ) := rfl
  rw [← hhq] at HQ
  rw [← hhr] at HR
  have hqe : exp ((w.qHiU : ℝ) / 100000) ≤ (eUp (U B.qH.2) : ℝ) := by
    refine le_trans (exp_le_exp.2 ?_) (le_eUp (by unfold U; positivity) ?_)
    · rw [U_cast]; exact div_le_div_of_nonneg_right (by exact_mod_cast hqh2) (by norm_num)
    · unfold U; rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : B.qH.2 ≤ 4096 * 100000)
  have hre : exp ((w.rHiU : ℝ) / 100000) ≤ (eUp (U B.rH.2) : ℝ) := by
    refine le_trans (exp_le_exp.2 ?_) (le_eUp (by unfold U; positivity) ?_)
    · rw [U_cast]; exact div_le_div_of_nonneg_right (by exact_mod_cast hrh2) (by norm_num)
    · unfold U; rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : B.rH.2 ≤ 4096 * 100000)
  have hqQ0 : (0 : ℝ) ≤ hqQ B Lq := by
    have := eNeg_pos hpq
    have : (0 : ℚ) ≤ hqQ B Lq :=
      add_nonneg hLq0 (mul_nonneg (mul_nonneg (by norm_num) (by unfold U; positivity)) this.le)
    exact_mod_cast this
  have hrQ0 : (0 : ℝ) ≤ hrQ B Lr := by
    have := eNeg_pos hpr
    have : (0 : ℚ) ≤ hrQ B Lr :=
      add_nonneg hLr0 (mul_nonneg (mul_nonneg (by norm_num) (by unfold U; positivity)) this.le)
    exact_mod_cast this
  have sq1 : winH ((w.qLoU : ℝ) / 100000) ((w.qHiU : ℝ) / 100000) ≤
      (sqU (hqQ B Lq) : ℝ) * (sqU (hqQ B Lq) : ℝ) :=
    HQ.trans (by exact_mod_cast hsq0)
  have sq2 : winH ((w.qLoU : ℝ) / 100000) ((w.qHiU : ℝ) / 100000) * exp ((w.qHiU : ℝ) / 100000) / 2 ≤
      (sqU (hqQ B Lq * eUp (U B.qH.2) / 2) : ℝ) * (sqU (hqQ B Lq * eUp (U B.qH.2) / 2) : ℝ) := by
    have : ((hqQ B Lq * eUp (U B.qH.2) / 2 : ℚ) : ℝ) ≤ ((sqU (hqQ B Lq * eUp (U B.qH.2) / 2) *
        sqU (hqQ B Lq * eUp (U B.qH.2) / 2) : ℚ) : ℝ) := by exact_mod_cast hsqh
    push_cast at this
    refine le_trans ?_ this
    exact div_le_div_of_nonneg_right (mul_le_mul HQ hqe (exp_pos _).le hqQ0) (by norm_num)
  have sr1 : winH ((w.rLoU : ℝ) / 100000) ((w.rHiU : ℝ) / 100000) ≤
      (sqU (hrQ B Lr) : ℝ) * (sqU (hrQ B Lr) : ℝ) :=
    HR.trans (by exact_mod_cast hsr0)
  have sr2 : winH ((w.rLoU : ℝ) / 100000) ((w.rHiU : ℝ) / 100000) * exp ((w.rHiU : ℝ) / 100000) / 2 ≤
      (sqU (hrQ B Lr * eUp (U B.rH.2) / 2) : ℝ) * (sqU (hrQ B Lr * eUp (U B.rH.2) / 2) : ℝ) := by
    have : ((hrQ B Lr * eUp (U B.rH.2) / 2 : ℚ) : ℝ) ≤ ((sqU (hrQ B Lr * eUp (U B.rH.2) / 2) *
        sqU (hrQ B Lr * eUp (U B.rH.2) / 2) : ℚ) : ℝ) := by exact_mod_cast hsrh
    push_cast at this
    refine le_trans ?_ this
    exact div_le_div_of_nonneg_right (mul_le_mul HR hre (exp_pos _).le hrQ0) (by norm_num)
  -- the s window: envelopes
  set AL : ℚ := U B.sL.1 with hAL
  set BL : ℚ := U B.sH.1 with hBL
  set BH : ℚ := U B.sH.2 with hBH
  set K2B : ℚ := k2Q B with hK2B
  have hw0 : (0 : ℝ) < 1 / 100 := by norm_num
  have hAL5 : (5 : ℝ) ≤ (AL : ℝ) := by
    rw [hAL, U_cast]; have : (500000 : ℝ) ≤ B.sL.1 := by exact_mod_cast hsL
    linarith
  have hALw : (1 : ℝ) / 100 < (AL : ℝ) := by linarith
  have ha : (AL : ℝ) ≤ (w.sLoU : ℝ) / 100000 := by
    rw [hAL, U_cast]; exact div_le_div_of_nonneg_right (by exact_mod_cast hs1) (by norm_num)
  have hab : (w.sLoU : ℝ) / 100000 ≤ (w.sHiU : ℝ) / 100000 :=
    div_le_div_of_nonneg_right (by exact_mod_cast (hs1'.trans (hsab.trans hsh1))) (by norm_num)
  have hb : (BL : ℝ) ≤ (w.sHiU : ℝ) / 100000 := by
    rw [hBL, U_cast]; exact div_le_div_of_nonneg_right (by exact_mod_cast hsh1) (by norm_num)
  have hbH : (w.sHiU : ℝ) / 100000 ≤ (BH : ℝ) := by
    rw [hBH, U_cast]; exact div_le_div_of_nonneg_right (by exact_mod_cast hsh2) (by norm_num)
  have hBL0 : (0 : ℝ) < (BL : ℝ) := by
    rw [hBL, U_cast]; have : (500000 : ℝ) ≤ B.sH.1 := by exact_mod_cast hsL.trans (by omega)
    positivity
  have hW0' : Real.log (((BH : ℝ) + 1 / 100) / ((AL : ℝ) - 1 / 100)) ≤ (W0 : ℝ) := by
    refine log_le_eLo (div_pos (by linarith [ha.trans (hab.trans hbH)]) (by linarith)) hW00 ?_
    have : (((BH + 1 / 100) / (AL - 1 / 100) : ℚ) : ℝ) ≤ (eLo W0 : ℝ) := by exact_mod_cast hW0
    push_cast at this; exact this
  have hK2 : k2Box (AL : ℝ) (BL : ℝ) (1 / 100) ≤ (K2B : ℝ) := by
    rw [hK2B]; unfold k2Q k2BoxQ k2Box; push_cast; rfl
  -- envA
  have hA := envA_le (α := 7 / 10) (r := 1 / 2) (ℓ := 1) (nb := 256) hw0 hALw ha hab hBL0 hb hbH hW0'
    hK2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsA := sum_le_rup (fun (n : ℕ) => 2 * cfac (7 / 10) (1 / 2) * binBox (W0 : ℝ) (AL : ℝ) (K2B : ℝ)
    (1 / 2 + (n : ℝ) * 1)) (fun n => c1 * binQ W0 AL K2B (1 / 2 + n))
    (fun n => by simp [c1, cfacQ, binQ, binBox, cfac]) 256
  have eA : (AQ B W0 : ℝ) = ((W0 * cfacQ (7 / 10) (1 / 2) : ℚ) : ℝ) +
      ((((List.range 256).map fun (n : ℕ) => rup 64 (c1 * binQ W0 AL K2B (1 / 2 + n))).sum : ℚ) : ℝ) +
      ((c1 / 1 * K2B / (1 / 2 + (256 - 1) * 1) : ℚ) : ℝ) := by
    unfold AQ envAQ; rw [Rat.cast_add, Rat.cast_add]
  have hAQ : envA ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (7 / 10) (1 / 2) 1 256 ≤
      (AQ B W0 : ℝ) := by
    refine hA.trans (le_of_le_of_eq (add_le_add (add_le_add (le_of_eq ?_) hsA) (le_of_eq ?_)) eA.symm)
    · simp [cfacQ, cfac]
    · simp [c1, cfacQ, cfac]
  have hS : envS w (1 / 2) 1 256 ≤ (AQ B W0 : ℝ) :=
    max_le (by exact_mod_cast hA0) hAQ
  have hS0 : 0 ≤ envS w (1 / 2) 1 256 := le_max_left _ _
  -- envB
  have hBq := envB_le (α := 7 / 10) (r := 1 / 2) (ℓ := 1) (nb := 256) (fun n => (lamQ n : ℝ)) hw0 hALw
    ha hab hBL0 hb hbH hW0' hK2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun n hn => lam_le hn) LX_le
  have hsB := sum_le_rup (fun (n : ℕ) => 2 * cfac (7 / 10) (1 / 2) * binBox (W0 : ℝ) (AL : ℝ) (K2B : ℝ)
    (1 / 2 + (n : ℝ) * 1) * (lamQ n : ℝ)) (fun n => c1 * binQ W0 AL K2B (1 / 2 + n) * lamQ n)
    (fun n => by simp [c1, cfacQ, binQ, binBox, cfac]) 256
  have eB : (envBQ W0 AL K2B : ℝ) =
      ((((List.range 256).map fun (n : ℕ) => rup 64 (c1 * binQ W0 AL K2B (1 / 2 + n) * lamQ n)).sum : ℚ) : ℝ) +
      ((c1 / 1 * K2B * ((LXq + 1) / (1 / 2 + (256 - 1) * 1) +
        (1 + 1 / 2) / (2 * (1 / 2 + (256 - 1) * 1) ^ 2)) : ℚ) : ℝ) := by
    unfold envBQ; rw [Rat.cast_add]
  have hBQ : envB ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (7 / 10) (1 / 2) 1 256 ≤
      (envBQ W0 AL K2B : ℝ) := by
    refine hBq.trans (le_of_le_of_eq (add_le_add hsB (le_of_eq ?_)) eB.symm)
    simp [c1, cfacQ, cfac]
  -- envExt
  have hlo : (0 : ℚ) ≤ AL - 1 / 100 := by
    have : (5 : ℚ) ≤ AL := by exact_mod_cast hAL5
    linarith
  have hex : exp (-((AL : ℝ) - 1 / 100) / 2) ≤ (eNeg ((AL - 1 / 100) / 2) : ℝ) := by
    have := eNeg_le (t := (AL - 1 / 100) / 2) (by positivity) hp2
    push_cast at this
    convert this using 2; ring
  have hex2 : exp (-((AL : ℝ) - 1 / 100) / 4) ≤ (eNeg ((AL - 1 / 100) / 4) : ℝ) := by
    have := eNeg_le (t := (AL - 1 / 100) / 4) (by positivity) hp4
    push_cast at this
    convert this using 2; ring
  have hex6 : exp (-((AL : ℝ) - 1 / 100) / 6) ≤ (eNeg ((AL - 1 / 100) / 6) : ℝ) := by
    have := eNeg_le (t := (AL - 1 / 100) / 6) (by positivity) hp6
    push_cast at this
    convert this using 2; ring
  have hE := envExt_le (bCell := bCell) hw0 (by linarith) ha hab hbH hW0' hb0 hbC hex
    (by exact_mod_cast hex4) hex2 hex6
  have hEQ : envExt ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) bCell ≤
      (envExtQ W0 AL bC : ℝ) := by
    refine hE.trans (le_of_eq ?_)
    simp only [envExtQ]; push_cast; ring
  have hC : envC w bCell (1 / 2) 1 256 ≤ (CQ B W0 bC : ℝ) := by
    refine max_le (by exact_mod_cast hC0) ?_
    have hG : (0 : ℝ) ≤ G07 := by unfold G07; norm_num
    have e : (CQ B W0 bC : ℝ) = (AQ B W0 : ℝ) * G07 + (envBQ W0 AL K2B : ℝ) + (envExtQ W0 AL bC : ℝ) := by
      simp only [CQ, Rat.cast_add, Rat.cast_mul, G07q, G07]; push_cast; ring
    rw [e]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hAQ hG) hBQ) hEQ
  have hC0' : 0 ≤ envC w bCell (1 / 2) 1 256 := le_max_left _ _
  -- the window constant
  have n1 : (0 : ℝ) ≤ (sqU (hqQ B Lq) : ℝ) := Rat.cast_nonneg.2 (sqU_nonneg _)
  have n2 : (0 : ℝ) ≤ (sqU (hqQ B Lq * eUp (U B.qH.2) / 2) : ℝ) := Rat.cast_nonneg.2 (sqU_nonneg _)
  have n3 : (0 : ℝ) ≤ (sqU (hrQ B Lr) : ℝ) := Rat.cast_nonneg.2 (sqU_nonneg _)
  have n4 : (0 : ℝ) ≤ (sqU (hrQ B Lr * eUp (U B.rH.2) / 2) : ℝ) := Rat.cast_nonneg.2 (sqU_nonneg _)
  have hW := winE_le sq1 n1 sq2 n2 sr1 n3 sr2 n4 hC0' hC hS0 hS hM0 hM0' hMH hMH' hM1 hM1' hI hI' km0_le km1_le sc_le pinv_le
  have hfdR : (0 : ℝ) < (w.facDen : ℝ) := by rw [hfd']; exact_mod_cast hfd
  calc 1 / (w.facDen : ℝ) * winE _ _ _ _ _ _ _ M0 MH M1 I
      ≤ 1 / (w.facDen : ℝ) * _ := mul_le_mul_of_nonneg_left hW (by positivity)
    _ = (boxQ B wt M0q MHq M1q Iq bC : ℝ) := by
      rw [hfd']
      simp only [boxQ, massQ]
      push_cast
      ring

end ChenRay.Switched
