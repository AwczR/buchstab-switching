import ChenRay.Switched.SwPieceSound
import ChenRay.Errors.OrdCertValid

/-!
# Chen's theorem on a segment from the ordinary side and the scaled switched side

* `chainOK a b Ps`: the pieces `Ps` tile `[a, b]`; `chain_cover` finds the piece of a point.
* `switched_pieces`: the switched sum at `Zc = D.toSeg.Zs N` is at most `hi · X · V_N(Zc)` on the
  whole segment, from `switched_N` and `piece_sound` on each piece.
* `chen_of_bounds`: `X · V · ordLo ≤ ordinaryScore`, `switchedTripleSum ≤ hi · X · V`, `hi < ordLo`
  and the level conditions give `N = p + m` with `p` prime and `Ω(m) ≤ 2`;
* `chen_segment`: all of it on a segment, the levels `1 ≤ Zc ≤ Y_sw`, `N < Zc Y_sw³` from `swNumChkN`.
-/

namespace ChenRay.Switched

open ChenRay.Rosser ChenRay.Support ChenRay.Errors ChenRay.Labels BuchstabSwitchingK2
  BuchstabSwitchingK2.FiniteSlabs Real Fx

/-- The pieces tile `[a, b]` end to end. -/
def chainOK : ℚ → ℚ → List SwPieceQ → Bool
  | _, _, [] => false
  | a, b, [P] => decide (P.aq = a ∧ P.bq = b)
  | a, b, P :: Q :: Ps => decide (P.aq = a) && chainOK P.bq b (Q :: Ps)

lemma chain_le : ∀ {a b : ℚ} {Ps : List SwPieceQ}, chainOK a b Ps = true →
    (∀ P ∈ Ps, P.aq ≤ P.bq) → a ≤ b
  | _, _, [], h, _ => by simp [chainOK] at h
  | a, b, [P], h, hP => by
    simp only [chainOK, decide_eq_true_eq] at h
    have := hP P (by simp); rw [h.1, h.2] at this; exact this
  | a, b, P :: Q :: Ps, h, hP => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := hP P (by simp)
    have h2 := chain_le h.2 fun R hR => hP R (List.mem_cons_of_mem _ hR)
    rw [h.1] at h1; exact h1.trans h2

lemma chain_cover : ∀ {a b : ℚ} {Ps : List SwPieceQ}, chainOK a b Ps = true →
    (∀ P ∈ Ps, P.aq ≤ P.bq) → ∀ {L : ℝ}, (a : ℝ) ≤ L → L ≤ b →
      ∃ P ∈ Ps, a ≤ P.aq ∧ P.bq ≤ b ∧ (P.aq : ℝ) ≤ L ∧ L ≤ P.bq
  | _, _, [], h, _, _, _, _ => by simp [chainOK] at h
  | a, b, [P], h, _, L, h1, h2 => by
    simp only [chainOK, decide_eq_true_eq] at h
    exact ⟨P, by simp, h.1.ge, h.2.le, by rw [h.1]; exact h1, by rw [h.2]; exact h2⟩
  | a, b, P :: Q :: Ps, h, hP, L, h1, h2 => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have hR : ∀ R ∈ Q :: Ps, R.aq ≤ R.bq := fun R hR => hP R (List.mem_cons_of_mem _ hR)
    by_cases hL : L ≤ P.bq
    · exact ⟨P, by simp, h.1.ge, chain_le h.2 hR, by rw [h.1]; exact h1, hL⟩
    · obtain ⟨R, hRm, hR1, hR2, hR3, hR4⟩ := chain_cover h.2 hR (le_of_lt (not_le.1 hL)) h2
      have := hP P (by simp)
      exact ⟨R, List.mem_cons_of_mem _ hRm, by rw [← h.1]; exact this.trans hR1, hR2, hR3, hR4⟩

/-- The numerical conditions of `switched_N` and of the levels `Zc ≤ Y`, `N < Zc Y³`. -/
def swNumChkN (D : OSegQ) (Z : ℕ) (zb zl : ℚ) (d : SegData) : Bool :=
  decide ((d.L0 : ℚ) / F ≤ D.L1 ∧ D.Λ * D.L1 ≤ (d.L1 : ℚ) / F ∧
    (Z : ℚ) * D.L1 / 4536 + 1 / 100 ≤ (d.y : ℚ) / F * D.L1 ∧ zb ≤ (Z : ℚ) * D.L1 / 4536 ∧
    (Z : ℚ) * (D.Λ * D.L1) / 4536 ≤ zl ∧ (D.Z : ℚ) * D.L1 + 4536 / 1000 ≤ Z * D.L1 ∧
    20 + 1 / 1000 ≤ (Z : ℚ) * D.L1 / 4536 ∧ 20 ≤ (D.Z : ℚ) * D.L1 / 4536 ∧
    (D.Z : ℚ) / 4536 ≤ (d.y : ℚ) / F ∧ 1 - (D.Z : ℚ) / 4536 - 3 * d.y / F ≤ 0 ∧
    (1 - (D.Z : ℚ) / 4536 - 3 * d.y / F) * D.L1 + 1 / 1000 < 0)

/-- **The scaled switched side of a segment**, from its rational pieces. -/
theorem switched_pieces (hGRH : CitedPremises.UpstreamGRHPremise) (hU : PSumUp) (hLow : PSumLow)
    (hL : LabelPremise) (hP : T0Premise)
    {D : OSegQ} (hS : D.toSeg.Base) {W : SwSegN} (hW : W.Valid)
    {d : SegData} (hside : segSide d = true) (hsum : SumOK d) {e0 : ℕ} {rest : List ℕ}
    (hw : winCheck d e0 rest = true) (hord : ordCheck d e0 D.Z D.Yc = true)
    (hnum : swNumChkN D W.Z W.zb W.zl d = true)
    {C : SwCertQ} (hSZ : D.Z = C.SZ) (hv : D.t0 * D.vs = C.v) (hZw : W.Z = C.Zw) (hK : W.K = (C.K : ℤ))
    (hTg : W.Tg = C.Tg) (hm0 : W.m0 = C.m0) (hmh : W.mh = C.mh) (hm1 : W.m1 = C.m1)
    (hMN : d.MN = C.MN) (hy : d.y = C.y) (hes : d.es = C.es) (he0 : e0 = C.e0)
    {Ps : List SwPieceQ} {hi : ℚ} (hch : chainOK D.L1 (D.Λ * D.L1) Ps = true)
    (hPs : ∀ P ∈ Ps, P.chk C = true ∧ P.val C ≤ hi)
    {N : ℕ} (heven : Even N) (hN1 : (D.L1 : ℝ) ≤ Real.log N) (hN2 : Real.log N ≤ (D.Λ : ℝ) * D.L1) :
    switchedTripleSum .linear N (D.toSeg.Zs N) (Real.exp ((edgeU d.y (Real.log N) : ℝ) / 100000)) ≤
      hi * (modeVolumeX .linear (N : ℝ) * sieveVolume N (D.toSeg.Zs N)) := by
  simp only [swNumChkN, decide_eq_true_eq] at hnum
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hnum
  have c1 : (d.L0 : ℝ) / F ≤ D.toSeg.L1 := by
    have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  have c2 : D.toSeg.Λ * D.toSeg.L1 ≤ (d.L1 : ℝ) / F := by
    have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
  have c3 : (W.Z : ℝ) * D.toSeg.L1 / 4536 + 1 / 100 ≤ (d.y : ℝ) / F * D.toSeg.L1 := by
    have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
  have c4 : (W.zb : ℝ) ≤ W.Z * D.toSeg.L1 / 4536 := by
    have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this
  have c5 : (W.Z : ℝ) * (D.toSeg.Λ * D.toSeg.L1) / 4536 ≤ W.zl := by
    have := (Rat.cast_le (K := ℝ)).2 h5; push_cast at this; exact this
  have c6 : (D.toSeg.Z : ℝ) * D.toSeg.L1 + 4536 / 1000 ≤ W.Z * D.toSeg.L1 := by
    have := (Rat.cast_le (K := ℝ)).2 h6; push_cast at this; exact this
  have c7 : 20 + 1 / 1000 ≤ (W.Z : ℝ) * D.toSeg.L1 / 4536 := by
    have := (Rat.cast_le (K := ℝ)).2 h7; push_cast at this; exact this
  have hab : ∀ P ∈ Ps, P.aq ≤ P.bq := fun P hP => by
    have := (hPs P hP).1
    simp only [SwPieceQ.chk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1.1.2.1
  obtain ⟨P, hPm, ha, hb, hL1, hL2⟩ := chain_cover hch hab (L := Real.log N) (by exact_mod_cast hN1)
    (by push_cast; exact hN2)
  have hsw := switched_N hGRH hU hLow hL hP hS hW hside hsum hw hord c1 c2 c3 c4 c5 c6 c7
    (a' := P.aq) (b' := P.bq) (by show (D.L1 : ℝ) ≤ P.aq; exact_mod_cast ha)
    (by show (P.bq : ℝ) ≤ (D.Λ : ℝ) * D.L1; have := (Rat.cast_le (K := ℝ)).2 hb; push_cast at this
        exact this)
    heven hL1 hL2 (fun _ => 1 / 2) (fun _ => 1) (fun _ => 256) (fun _ _ => by norm_num)
  have hps := piece_sound (S := D.toSeg) (N := N) hSZ hv hZw hK hTg hm0 hmh hm1 hMN hy hes he0
    (hPs P hPm).1 hL1 hL2
  have hval : (P.val C : ℝ) ≤ hi := by exact_mod_cast (hPs P hPm).2
  have hXV : 0 ≤ modeVolumeX .linear (N : ℝ) * sieveVolume N (D.toSeg.Zs N) := by
    have hN0 : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · exfalso; subst h
        have hZ0 : (0 : ℝ) ≤ W.Z := Nat.cast_nonneg _
        have : (W.Z : ℝ) * D.toSeg.L1 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hZ0 (by show (D.L1 : ℝ) ≤ 0; simpa using hN1)
        linarith
      · exact h
    exact (mul_pos (modeVolumeX_pos .linear (Nat.cast_pos.2 hN0)) (sieveVolume_pos_of_even heven _)).le
  exact hsw.trans (mul_le_mul_of_nonneg_right (hps.trans hval) hXV)

/-- **Chen from the two sides**: `X V ordLo ≤ ordinaryScore`, `switchedTripleSum ≤ hi X V`, `hi < ordLo`. -/
theorem chen_of_bounds {N : ℕ} {Zc Y ordLo hi XV : ℝ} (hZ1 : 1 ≤ Zc) (hZY : Zc ≤ Y)
    (hNY : (N : ℝ) < Zc * Y ^ 3) (hord : XV * ordLo ≤ ordinaryScore .linear N Zc Y)
    (hsw : switchedTripleSum .linear N Zc Y ≤ hi * XV) (hlt : hi < ordLo) (hXV : 0 < XV) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ omegaMult m ≤ 2 := by
  have h := chen_pointwise_weighted_ineq .linear hZ1 hZY hNY
  have hpos : 0 < weightedChenCount .linear N := by nlinarith
  obtain ⟨p, hpN, hp, hm, hΩ⟩ := exists_prime_add_omegaMult_le_two_of_weightedChenCount_pos hpos
  exact ⟨p, N - p, hp, hm, by omega, hΩ⟩

/-- **Chen's theorem on a segment**: the scaled switched side from its rational pieces
(`switched_pieces`), the ordinary side `hOrd` at the level `Zc = D.toSeg.Zs N`, and `hi < ordLo`. -/
theorem chen_segment (hGRH : CitedPremises.UpstreamGRHPremise) (hU : PSumUp) (hLow : PSumLow)
    (hL : LabelPremise) (hP : T0Premise)
    {D : OSegQ} (hS : D.toSeg.Base) {W : SwSegN} (hW : W.Valid)
    {d : SegData} (hside : segSide d = true) (hsum : SumOK d) {e0 : ℕ} {rest : List ℕ}
    (hw : winCheck d e0 rest = true) (hord : ordCheck d e0 D.Z D.Yc = true)
    (hnum : swNumChkN D W.Z W.zb W.zl d = true)
    {C : SwCertQ} (hSZ : D.Z = C.SZ) (hv : D.t0 * D.vs = C.v) (hZw : W.Z = C.Zw) (hK : W.K = (C.K : ℤ))
    (hTg : W.Tg = C.Tg) (hm0 : W.m0 = C.m0) (hmh : W.mh = C.mh) (hm1 : W.m1 = C.m1)
    (hMN : d.MN = C.MN) (hy : d.y = C.y) (hes : d.es = C.es) (he0 : e0 = C.e0)
    {Ps : List SwPieceQ} {hi : ℚ} (hch : chainOK D.L1 (D.Λ * D.L1) Ps = true)
    (hPs : ∀ P ∈ Ps, P.chk C = true ∧ P.val C ≤ hi) {ordLo : ℚ} (hlt : hi < ordLo)
    {N : ℕ} (heven : Even N) (hN1 : (D.L1 : ℝ) ≤ Real.log N) (hN2 : Real.log N ≤ (D.Λ : ℝ) * D.L1)
    (hOrd : ∀ Y : ℝ, Y ≤ Real.exp (D.Yc * Real.log N / 1512) →
      modeVolumeX .linear (N : ℝ) * sieveVolume N (D.toSeg.Zs N) * ordLo ≤
        ordinaryScore .linear N (D.toSeg.Zs N) Y) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ omegaMult m ≤ 2 := by
  have hsw := switched_pieces hGRH hU hLow hL hP hS hW hside hsum hw hord hnum hSZ hv hZw hK hTg hm0
    hmh hm1 hMN hy hes he0 hch hPs heven hN1 hN2
  simp only [swNumChkN, decide_eq_true_eq] at hnum
  obtain ⟨h1, -, -, -, -, -, -, h8, h9, h10, h11⟩ := hnum
  have c1 : (d.L0 : ℝ) / F ≤ D.toSeg.L1 := by
    have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  have hYlt := switched_real_Y (S := D.toSeg) hord c1 hN1
  set L := Real.log N with hLdef
  set Ysw := Real.exp ((edgeU d.y L : ℝ) / 100000) with hYdef
  -- the levels
  have r8 : (20 : ℝ) ≤ D.Z * D.L1 / 4536 := by
    have := (Rat.cast_le (K := ℝ)).2 h8; push_cast at this; exact this
  have r9 : (D.Z : ℝ) / 4536 ≤ d.y / F := by
    have := (Rat.cast_le (K := ℝ)).2 h9; push_cast at this; exact this
  have r10 : 1 - (D.Z : ℝ) / 4536 - 3 * d.y / F ≤ 0 := by
    have := (Rat.cast_le (K := ℝ)).2 h10; push_cast at this; exact this
  have r11 : (1 - (D.Z : ℝ) / 4536 - 3 * d.y / F) * D.L1 + 1 / 1000 < 0 := by
    have := (Rat.cast_lt (K := ℝ)).2 h11; push_cast at this; exact this
  have hZ0 : (0 : ℝ) ≤ D.Z := Nat.cast_nonneg _
  have hL1pos : (0 : ℝ) < D.L1 := by
    by_contra hc; push Not at hc
    have : (D.Z : ℝ) * D.L1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hZ0 hc
    linarith
  set x : ℝ := D.Z * L / 4536 with hx
  have hx20 : 20 ≤ x := by
    have : (D.Z : ℝ) * D.L1 ≤ D.Z * L := mul_le_mul_of_nonneg_left hN1 hZ0
    rw [hx]; linarith
  have hZs : D.toSeg.Zs N = (((⌈Real.exp x⌉₊ - 1 : ℕ) : ℝ)) := rfl
  have hlo := log_ceil_sub_ge hx20
  have hhi := log_ceil_sub_le (show (1 : ℝ) ≤ x by linarith)
  rw [← hZs] at hlo hhi
  have hZs0 : 0 < D.toSeg.Zs N := by
    have hnn : (0 : ℝ) ≤ D.toSeg.Zs N := by rw [hZs]; exact Nat.cast_nonneg _
    rcases hnn.lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at hlo; linarith
  have hZsE : D.toSeg.Zs N = Real.exp (Real.log (D.toSeg.Zs N)) := (Real.exp_log hZs0).symm
  have hZ1 : 1 ≤ D.toSeg.Zs N := by
    rw [hZsE]; exact Real.one_le_exp (by linarith)
  have hL0 : 0 ≤ L := by linarith
  have hyL : (d.y : ℝ) / F * L ≤ (edgeU d.y L : ℝ) / 100000 := by
    unfold edgeU
    rw [le_div_iff₀ (by norm_num)]
    exact Nat.le_ceil _
  have hZY : D.toSeg.Zs N ≤ Ysw := by
    rw [hZsE, hYdef]
    refine Real.exp_le_exp.2 (hhi.trans ?_)
    refine le_trans ?_ hyL
    rw [hx]
    have := mul_le_mul_of_nonneg_right r9 hL0
    linarith [show (D.Z : ℝ) * L / 4536 = D.Z / 4536 * L by ring]
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso; rw [h] at hLdef; simp at hLdef; linarith
    · exact h
  have hNY : (N : ℝ) < D.toSeg.Zs N * Ysw ^ 3 := by
    have hN : (N : ℝ) = Real.exp L := (Real.exp_log (Nat.cast_pos.2 hN0)).symm
    rw [hN, hZsE, hYdef, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_lt_exp.2 ?_
    have hc : (1 - (D.Z : ℝ) / 4536 - 3 * d.y / F) * L ≤ (1 - (D.Z : ℝ) / 4536 - 3 * d.y / F) * D.L1 :=
      mul_le_mul_of_nonpos_left hN1 r10
    have e3 : ((3 : ℕ) : ℝ) * ((edgeU d.y L : ℝ) / 100000) ≥ 3 * ((d.y : ℝ) / F * L) := by
      push_cast; linarith
    have hcL : (1 - (D.Z : ℝ) / 4536 - 3 * d.y / F) * L + 1 / 1000 < 0 := by linarith
    have expand : (1 - (D.Z : ℝ) / 4536 - 3 * d.y / F) * L = L - x - 3 * ((d.y : ℝ) / F * L) := by
      rw [hx]; ring
    linarith
  have hXV : 0 < modeVolumeX .linear (N : ℝ) * sieveVolume N (D.toSeg.Zs N) :=
    mul_pos (modeVolumeX_pos .linear (Nat.cast_pos.2 hN0)) (sieveVolume_pos_of_even heven _)
  exact chen_of_bounds hZ1 hZY hNY (hOrd Ysw hYlt.le) hsw (by exact_mod_cast hlt) hXV

end ChenRay.Switched
