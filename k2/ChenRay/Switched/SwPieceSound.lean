import ChenRay.Switched.SwPiece

/-!
# Soundness of the rational switched constant of a piece

`piece_sound`: once `P.chk C` passes and the segment's data match `C`, `swHiN ≤ P.val C` at every `N`
with `aq ≤ log N ≤ bq`.
-/

namespace ChenRay.Switched

open ChenRay.Rosser ChenRay.Support ChenRay.Errors ChenRay.Labels BuchstabSwitchingK2
  BuchstabSwitchingK2.FiniteSlabs Real Fx

/-- `log(⌈e^x⌉ - 1) ≤ x` for `x ≥ 1`. -/
lemma log_ceil_sub_le {x : ℝ} (hx : 1 ≤ x) : Real.log (((⌈exp x⌉₊ - 1 : ℕ) : ℝ)) ≤ x := by
  have he : (0 : ℝ) < exp x := exp_pos x
  have h2 : 1 ≤ ⌈exp x⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have hlt : (⌈exp x⌉₊ : ℝ) < exp x + 1 := Nat.ceil_lt_add_one he.le
  have hge : exp x - 1 ≤ (((⌈exp x⌉₊ - 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub h2, Nat.cast_one]; linarith [Nat.le_ceil (exp x)]
  have hpos : 0 < exp x - 1 := by have := add_one_le_exp x; linarith
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le hpos hge), Nat.cast_sub h2, Nat.cast_one]
  linarith

lemma forall₂_zip_fst {α β γ : Type*} {R : α → β → Prop} :
    ∀ {ws : List α} {Bs : List β} {ts : List γ}, List.Forall₂ R ws Bs → ts.length = Bs.length →
      List.Forall₂ (fun w p => R w p.1) ws (Bs.zip ts)
  | [], [], _, _, _ => by simp
  | _ :: _, _ :: _, [], _, h => by simp at h
  | _ :: _, _ :: _, _ :: _, List.Forall₂.cons h1 h2, h => by
    simp only [List.zip_cons_cons]
    exact List.Forall₂.cons h1 (forall₂_zip_fst h2 (by simpa using h))

lemma forall₂_of_zip {α β : Type*} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (∀ p ∈ xs.zip ys, R p.1 p.2) →
      List.Forall₂ R xs ys
  | [], [], _, _ => List.Forall₂.nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, hR => by
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hR
    exact List.Forall₂.cons hR.1 (forall₂_of_zip (by simpa using h) hR.2)

/-- A sum over windows is bounded by a rational sum over matched (box, witness) pairs. -/
lemma sum_le_zipQ {α β : Type*} {R : α → β → Prop} {Q : β → Prop} {f : α → ℝ} {g : β → ℚ}
    (h : ∀ w B, R w B → Q B → f w ≤ g B) :
    ∀ {ws : List α} {Bs : List β}, List.Forall₂ R ws Bs → (∀ B ∈ Bs, Q B) →
      (ws.map f).sum ≤ (((Bs.map g).sum : ℚ) : ℝ)
  | [], [], _, _ => by simp
  | _ :: _, B :: _, List.Forall₂.cons h1 h2, hQ => by
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]
    exact add_le_add (h _ _ h1 (hQ B (by simp)))
      (sum_le_zipQ h h2 fun B hB => hQ B (List.mem_cons_of_mem _ hB))

lemma edgeOK_mem {P : SwPieceQ} {e : ℕ} {I : ℕ × ℕ} (h : P.edgeOK e I = true)
    {L : ℝ} (hL1 : (P.aq : ℝ) ≤ L) (hL2 : L ≤ P.bq) : inI (edgeU e L) I := by
  simp only [SwPieceQ.edgeOK, decide_eq_true_eq] at h
  exact edgeU_mem h.1 h.2.1 h.2.2 hL1 hL2

/-- **The rational switched constant of a piece bounds `swHiN`.** -/
theorem piece_sound {S : OrdSeg} {W : SwSegN} {d : SegData} {e0 N : ℕ} {C : SwCertQ} {P : SwPieceQ}
    (hSZ : S.Z = C.SZ) (hv : S.t0 * S.vs = C.v) (hZw : W.Z = C.Zw) (hK : W.K = (C.K : ℤ))
    (hTg : W.Tg = C.Tg) (hm0 : W.m0 = C.m0) (hmh : W.mh = C.mh) (hm1 : W.m1 = C.m1)
    (hMN : d.MN = C.MN) (hy : d.y = C.y) (hes : d.es = C.es) (he0 : e0 = C.e0)
    (hc : P.chk C = true) (hN1 : (P.aq : ℝ) ≤ Real.log N) (hN2 : Real.log N ≤ P.bq) :
    swHiN S W d e0 N P.aq P.bq (fun _ => 1 / 2) (fun _ => 1) (fun _ => 256) ≤ (P.val C : ℝ) := by
  simp only [SwPieceQ.chk, SwPieceQ.chkT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨ha0, hab, hwl, hel, h3, hb1, hb2, hb3, hb4, he1, he2, hv0, hpre0, hT1a, hT1b, hEl, huL,
    heuL, heu1, hR0, hh10, hh1, hh20, hh2, hIq, hm00, hmh0, hm10, hTg0, hT30⟩, hyE⟩, hesE⟩, hbox⟩, hT3t⟩ := hc
  set L := Real.log N with hLdef
  have hvR : S.v = (C.v : ℝ) := by unfold OrdSeg.v; rw [← Rat.cast_mul, hv]
  have haR : (0 : ℝ) < P.aq := by exact_mod_cast ha0
  have hbR : (P.aq : ℝ) ≤ P.bq := by exact_mod_cast hab
  have hvR0 : (0 : ℝ) < C.v := by exact_mod_cast hv0
  have hZwR : (W.Z : ℝ) = C.Zw := by rw [hZw]
  have hSZR : (S.Z : ℝ) = C.SZ := by rw [hSZ]
  have hKR : (W.K : ℝ) = C.K := by rw [hK]; push_cast; rfl
  unfold swHiN SwPieceQ.val
  rw [Rat.cast_add, Rat.cast_add, Rat.cast_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · -- T1
    set t : ℚ := P.aq - C.Zw * P.bq / 4536 with ht
    have hE := eNeg_le hT1a hT1b
    have htR : (t : ℝ) = P.aq - C.Zw * P.bq / 4536 := by rw [ht]; push_cast; ring
    have hx : exp (W.Z * L / 4536 - 1 / 1000 - P.aq) ≤ exp (-(t : ℝ)) := by
      refine exp_le_exp.2 ?_
      rw [htR, hZwR]
      have : (C.Zw : ℝ) * L ≤ C.Zw * P.bq := mul_le_mul_of_nonneg_left hN2 (by positivity)
      linarith
    unfold SwPieceQ.T1
    have e1 : ((2 * P.bq / C.v * (1 / eLo t) : ℚ) : ℝ) = 2 * (P.bq : ℝ) / C.v * (eNeg t : ℝ) := by
      unfold eNeg; push_cast; ring
    rw [e1, hvR]
    exact mul_le_mul_of_nonneg_left (hx.trans hE) (div_nonneg (by linarith) hvR0.le)
  · -- T2
    have hEl0 : (2 : ℝ) < P.El := by exact_mod_cast hEl
    have hcnt : P.e0lo ≤ edgeU e0 L := by
      have h1' : (((P.e0lo - 1 : ℕ) : ℚ) : ℝ) < (((C.e0 : ℚ) / F * P.aq * 100000 : ℚ) : ℝ) := by
        exact_mod_cast he2
      push_cast at h1'
      have hc0 : (0 : ℝ) ≤ (C.e0 : ℝ) / F := by positivity
      have : P.e0lo - 1 < edgeU e0 L := by
        unfold edgeU; rw [Nat.lt_ceil, he0]
        have := mul_le_mul_of_nonneg_left hN1 hc0
        nlinarith
      omega
    set E := exp ((edgeU e0 L : ℝ) / 100000) with hE
    have hElE : (P.El : ℝ) ≤ E := by
      refine (eLo_le (by unfold U; positivity)).trans (exp_le_exp.2 ?_)
      rw [U_cast]; exact div_le_div_of_nonneg_right (by exact_mod_cast hcnt) (by norm_num)
    have hB : (E - 1) / (E - 2) ≤ 1 + 1 / ((P.El : ℝ) - 2) := by
      have e : (E - 1) / (E - 2) = 1 + 1 / (E - 2) := by
        field_simp [show E - 2 ≠ 0 by linarith]; ring
      rw [e]
      exact add_le_add le_rfl (one_div_le_one_div_of_le (by linarith) (by linarith))
    -- the ratio factor
    set x : ℝ := S.Z * L / 4536 with hx
    have hxR : x = C.SZ * L / 4536 := by rw [hx, hSZR]
    have huLR : (P.uL C : ℝ) = C.SZ * P.aq / 4536 - 1 / 1000000 := by
      unfold SwPieceQ.uL; push_cast; ring
    have huL20 : (20 : ℝ) ≤ P.uL C := by exact_mod_cast huL
    have hSZ0 : (0 : ℝ) ≤ C.SZ := Nat.cast_nonneg _
    have hxa : (C.SZ : ℝ) * P.aq ≤ C.SZ * L := mul_le_mul_of_nonneg_left hN1 hSZ0
    have hxb : (C.SZ : ℝ) * L ≤ C.SZ * P.bq := mul_le_mul_of_nonneg_left hN2 hSZ0
    have hx20 : 20 ≤ x := by rw [hxR]; linarith
    have hlz1 := log_ceil_sub_ge hx20
    have hlz2 := log_ceil_sub_le (show (1 : ℝ) ≤ x by linarith)
    have hZs : Real.log (S.Zs N) = Real.log (((⌈exp x⌉₊ - 1 : ℕ) : ℝ)) := rfl
    have hZwa : (4536 / 1000 : ℝ) < C.Zw * P.aq := by
      have := (Rat.cast_lt (K := ℝ)).2 hR0; push_cast at this; linarith
    have hZw0 : (0 : ℝ) ≤ C.Zw := Nat.cast_nonneg _
    have hZwL : (C.Zw : ℝ) * P.aq ≤ C.Zw * L := mul_le_mul_of_nonneg_left hN1 hZw0
    have hZwb : (C.Zw : ℝ) * L ≤ C.Zw * P.bq := mul_le_mul_of_nonneg_left hN2 hZw0
    have hls' : (0 : ℝ) < C.Zw * L / 4536 - 1 / 1000 := by linarith
    have hls : (0 : ℝ) < W.Z * L / 4536 - 1 / 1000 := by rw [hZwR]; exact hls'
    have hRV := rv_le (lz := Real.log (S.Zs N)) (ls := W.Z * L / 4536 - 1 / 1000) (b := P.bq)
      (uL := P.uL C) (uH := P.uH C) (vH := P.vH C) (R := P.R C) (eu := P.eu C) (h1 := P.h1 C)
      (h2 := P.h2 C) (by linarith) (by rw [hZs]; linarith)
      (by rw [hZs]; refine hlz2.trans ?_; rw [hxR]; unfold SwPieceQ.uH; push_cast; linarith)
      hls (by rw [hZwR]; unfold SwPieceQ.vH; push_cast; linarith)
      (by
        rw [hZs]
        have hlz0 : 0 ≤ Real.log (((⌈exp x⌉₊ - 1 : ℕ) : ℝ)) := by linarith
        refine (div_le_div_of_nonneg_right hlz2 hls.le).trans ?_
        unfold SwPieceQ.R; push_cast
        rw [hxR, hZwR, div_le_div_iff₀ hls' (by linarith)]
        nlinarith)
      (by
        calc exp (-(P.uL C : ℝ) / 2) = exp (-(((P.uL C / 2 : ℚ)) : ℝ)) := by congr 1; push_cast; ring
          _ ≤ _ := eNeg_le (by linarith [show (0 : ℚ) ≤ P.uL C by linarith]) heuL)
      (by exact_mod_cast heu1) (by linarith)
      (le_of_eq (by unfold SwPieceQ.h1; push_cast; ring))
      (le_of_eq (by unfold SwPieceQ.h2; push_cast; ring))
    have hR0' : (0 : ℝ) ≤ P.R C := by
      unfold SwPieceQ.R; push_cast
      exact div_nonneg (by positivity) (by linarith)
    have hRV' : RVexpr (Real.log (S.Zs N)) (W.Z * L / 4536 - 1 / 1000) P.bq ≤
        (P.R C : ℝ) * (eUp (P.h1 C) : ℝ) * (eUp (P.h2 C) : ℝ) :=
      hRV.trans (mul_le_mul (mul_le_mul_of_nonneg_left (le_eUp hh10 hh1) hR0') (le_eUp hh20 hh2)
        (exp_pos _).le (mul_nonneg hR0' (le_trans (exp_pos _).le (le_eUp hh10 hh1))))
    have hRV0 : 0 ≤ RVexpr (Real.log (S.Zs N)) (W.Z * L / 4536 - 1 / 1000) P.bq := by
      unfold RVexpr; positivity
    have e2 : ((P.T2 C : ℚ) : ℝ) = (1 + (C.Tg : ℝ)) * (1 + 1 / ((P.El : ℝ) - 2)) * (P.R C : ℝ) *
        (eUp (P.h1 C) : ℝ) * (eUp (P.h2 C) : ℝ) * ((C.MN : ℝ) / (F : ℝ) ^ 3) := by
      unfold SwPieceQ.T2; push_cast; ring
    rw [e2, hTg, hMN]
    have hTg' : (0 : ℝ) ≤ 1 + C.Tg := by
      have : (0 : ℝ) ≤ C.Tg := by exact_mod_cast hTg0
      linarith
    have hB0 : 0 ≤ 1 + 1 / ((P.El : ℝ) - 2) := by
      have : 0 < 1 / ((P.El : ℝ) - 2) := one_div_pos.2 (by linarith)
      linarith
    have hMF : (0 : ℝ) ≤ (C.MN : ℝ) / (F : ℝ) ^ 3 := by positivity
    calc (1 + (C.Tg : ℝ)) * ((E - 1) / (E - 2)) *
          RVexpr (Real.log (S.Zs N)) (W.Z * L / 4536 - 1 / 1000) P.bq * ((C.MN : ℝ) / (F : ℝ) ^ 3)
        ≤ (1 + (C.Tg : ℝ)) * (1 + 1 / ((P.El : ℝ) - 2)) *
          ((P.R C : ℝ) * (eUp (P.h1 C) : ℝ) * (eUp (P.h2 C) : ℝ)) * ((C.MN : ℝ) / (F : ℝ) ^ 3) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hB hTg') hRV' hRV0
            (mul_nonneg hTg' hB0)) hMF
      _ = _ := by ring
  · -- T3
    have hpre : 2 * (P.aq : ℝ) * exp (-(P.aq : ℝ) / 2) / S.v ≤ (P.pre C : ℝ) := by
      have hE := eNeg_le (t := P.aq / 2) (by linarith) hpre0
      have e : ((P.pre C : ℚ) : ℝ) = 2 * (P.aq : ℝ) * (eNeg (P.aq / 2) : ℝ) / C.v := by
        unfold SwPieceQ.pre eNeg; push_cast; field_simp
      rw [e, hvR]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) hvR0.le
      calc exp (-(P.aq : ℝ) / 2) = exp (-(((P.aq / 2 : ℚ)) : ℝ)) := by congr 1; push_cast; ring
        _ ≤ _ := hE
    have hT3R : (0 : ℝ) ≤ (P.t3 : ℝ) := by exact_mod_cast hT30
    have hT3t' : (P.T3 C : ℝ) ≤ (P.t3 : ℝ) := by exact_mod_cast hT3t
    have hIeq : alphaN (P.bq : ℝ) * (C.K : ℝ) = ((P.Iq C : ℚ) : ℝ) := by
      unfold SwPieceQ.Iq alphaNQ alphaN; push_cast; ring
    have hIq0 : 0 ≤ P.Iq C := by
      unfold SwPieceQ.Iq alphaNQ
      exact mul_nonneg (div_nonneg (by linarith) (by norm_num)) (Nat.cast_nonneg _)
    have hm0R : (0 : ℝ) ≤ C.m0 := by exact_mod_cast hm00
    have hmhR : (0 : ℝ) ≤ C.mh := by exact_mod_cast hmh0
    have hM0' : exp (alphaN P.bq * C.K) * (C.m0 : ℝ) ≤ ((P.M0q C : ℚ) : ℝ) := by
      unfold SwPieceQ.M0q; rw [Rat.cast_mul, hIeq]
      exact mul_le_mul_of_nonneg_right (le_eUp hIq0 hIq) hm0R
    have hMH' : exp (1 / 2 * alphaN P.bq * C.K) * (C.mh : ℝ) ≤ ((P.MHq C : ℚ) : ℝ) := by
      unfold SwPieceQ.MHq; rw [Rat.cast_mul]
      have e : (1 / 2 * alphaN P.bq * C.K : ℝ) = ((P.Iq C / 2 : ℚ) : ℝ) := by
        rw [Rat.cast_div, ← hIeq]; push_cast; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_eUp (by linarith) (by linarith)) hmhR
    have hI0 : 0 ≤ alphaN (P.bq : ℝ) * (C.K : ℝ) := by rw [hIeq]; exact_mod_cast hIq0
    have hF := forall₂_zip_fst (segWins_boxes (y := C.y) (es := C.es) (L := L)
      (forall₂_of_zip hel.symm fun p hp => edgeOK_mem (hesE p hp) hN1 hN2) (edgeOK_mem hyE hN1 hN2)
      (bUof_mem hb1 hb2 hb3 hb4 hN1 hN2) h3) hwl
    have hS := sum_le_zipQ (Q := fun Bw : WBox × (ℚ × ℚ × ℚ) => boxChk Bw.1 Bw.2 P.bq = true)
      (g := fun Bw => boxQ Bw.1 Bw.2 (P.M0q C) (P.MHq C) C.m1 (P.Iq C) P.bq)
      (f := fun w => (1 / (w.facDen : ℝ)) *
          winE (winH ((w.qLoU : ℝ) / 100000) ((w.qHiU : ℝ) / 100000))
            (Real.exp ((w.qHiU : ℝ) / 100000))
            (winH ((w.rLoU : ℝ) / 100000) ((w.rHiU : ℝ) / 100000))
            (Real.exp ((w.rHiU : ℝ) / 100000))
            (envC w P.bq (1 / 2) 1 256) (envS w (1 / 2) 1 256) (envS w (1 / 2) 1 256)
            (Real.exp (alphaN P.bq * C.K) * (C.m0 : ℝ)) (Real.exp (1 / 2 * alphaN P.bq * C.K) * (C.mh : ℝ))
            (C.m1 : ℝ) (alphaN P.bq * C.K))
      (fun w Bw hw hB => box_sound hB hw (by linarith) le_rfl (mul_nonneg (exp_pos _).le hm0R) hM0'
        (mul_nonneg (exp_pos _).le hmhR) hMH' (by exact_mod_cast hm10) le_rfl hI0 hIeq.le) hF hbox
    rw [hy, hes, hm0, hmh, hm1, hKR]
    calc _ ≤ 2 * (P.aq : ℝ) * exp (-(P.aq : ℝ) / 2) / S.v * (P.t3 : ℝ) :=
          mul_le_mul_of_nonneg_left (hS.trans hT3t') (div_nonneg (by positivity) (by rw [hvR]; exact hvR0.le))
      _ ≤ _ := mul_le_mul_of_nonneg_right hpre hT3R

end ChenRay.Switched
