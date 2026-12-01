import ChenRay.Switched.SegmentReal
import ChenRay.Support.MomInterpC

/-!
# The `N`-scaled switched bound of a segment

`switched_real` puts the switched sieve at the fixed level `log z_s = W.Z · L1/4536` and takes the
switched moments at the segment top, which costs up to a factor `Λ` in the ratio term and
`e^{α (Λ - 1) L1 K}` in the moment term. Here everything scales with `log N`:

* the switched level `logZs = W.Z log N/4536 - 1/1000`, `z = ⌊e^{logZs}⌋₊ + 1`, `log z ≤ y_N = W.Z log N/4536`;
* the moments at `α_N = (1 - σ) y_N/(W.Z (1 - η))`, bounded through `segM_interp_max` by the bottom
  (`α = L1/(4536 (1-η))`) and top (`α = Λ L1/(4536 (1-η))`) moment runs: `M ≤ e^{α_N K} max(s_b, s_t)`
  (`mom_scaled`; the `SwSegN.Valid` fields `mom0`, `momH`);
* the support bound `a_N K`, `a_N = y_N/(W.Z (1 - η))`;
* the window, edge and ratio terms at the actual `log N`, with `a, b` the ends of a piece `[a', b']`
  of `[L1, Λ L1]` containing `log N` (`switched_N`, constant `swHiN`).
-/

namespace ChenRay.Switched

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support ChenRay.Errors ChenRay.Labels
  BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs Finset Fx
open scoped Classical

/-- **Scaled switched moments**: the real moments at `α_y = (1 - k/2) y/(Z(1-η))`, `log z ≤ y`, from
two moment runs at `αb ≤ α_y ≤ αt` (bounds `e^{α K} s`). -/
theorem mom_scaled (hL : LabelPremise) {z : ℝ} (hz1 : Real.exp 20 ≤ z) {Z : ℕ} (hZ : 0 < Z)
    (hZp : Z + 2 ≤ 3001) {y : ℝ} (hy : Real.log z ≤ y) {k : ℕ} (hk : k ≤ 2) (js : List (ℕ × ℕ))
    {αb αt : ℝ} (hb : αb ≤ (1 - (k : ℝ) / 2) * y / (Z * (1 - 1 / 2000)))
    (ht : (1 - (k : ℝ) / 2) * y / (Z * (1 - 1 / 2000)) ≤ αt) {K : ℤ} {sb st : ℝ}
    (Hb : M true K (segMItems (endpoint (gOf (primesDesc z))) Z (primesDesc z).length αb k js) ≤
      Real.exp (αb * K) * sb)
    (Ht : M true K (segMItems (endpoint (gOf (primesDesc z))) Z (primesDesc z).length αt k js) ≤
      Real.exp (αt * K) * st) :
    M true K ((realPItems z Z js).map (scale (uw k))) ≤
      Real.exp ((1 - (k : ℝ) / 2) * y / (Z * (1 - 1 / 2000)) * K) * max sb st := by
  set α := (1 - (k : ℝ) / 2) * y / (Z * (1 - 1 / 2000)) with hα
  have hy0 : 0 ≤ y := by
    have : (20 : ℝ) ≤ Real.log z := by rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos _) hz1
    linarith
  have hk2 : (0 : ℝ) ≤ 1 - (k : ℝ) / 2 := by
    have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    linarith
  have hZR : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hα0 : 0 ≤ α := div_nonneg (mul_nonneg hk2 hy0) (by positivity)
  have h1 := real_mom_le hL hz1 hZ hZp hy hk (by rw [hα]) hα0 js true K
  have H := winHyp_primes (primesDesc z) hZ fun p hp => by have := primesDesc_ge z p hp; omega
  have h2 := segM_interp_max H hb ht k js true K
  have eb : Real.exp (-αb * K) * M true K (segMItems (endpoint (gOf (primesDesc z))) Z
      (primesDesc z).length αb k js) ≤ sb := by
    have := mul_le_mul_of_nonneg_left Hb (Real.exp_pos (-αb * K)).le
    rwa [← mul_assoc, ← Real.exp_add, show -αb * K + αb * K = 0 by ring, Real.exp_zero, one_mul] at this
  have et : Real.exp (-αt * K) * M true K (segMItems (endpoint (gOf (primesDesc z))) Z
      (primesDesc z).length αt k js) ≤ st := by
    have := mul_le_mul_of_nonneg_left Ht (Real.exp_pos (-αt * K)).le
    rwa [← mul_assoc, ← Real.exp_add, show -αt * K + αt * K = 0 by ring, Real.exp_zero, one_mul] at this
  have h3 := h2.trans (max_le_max eb et)
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (α * K)).le
  rw [← mul_assoc, ← Real.exp_add, show α * K + -α * K = 0 by ring, Real.exp_zero, one_mul] at h4
  exact h1.trans h4

/-- The switched data of a segment for the scaled bound: `zb`/`zl` are `W.Z L1/4536` and
`W.Z Λ L1/4536`; `m0 mh m1` are the scaled moment bounds. -/
structure SwSegN where
  Z : ℕ
  js : List (ℕ × ℕ)
  zb : ℚ
  zl : ℚ
  t0 : ℚ
  K : ℤ
  Tg : ℚ
  m0 : ℚ
  mh : ℚ
  m1 : ℚ

namespace SwSegN

variable (W : SwSegN)

/-- The obligations of the scaled switched data (none depends on `N`). -/
structure Valid : Prop where
  Z_pos : 0 < W.Z
  Z_le : W.Z + 2 ≤ 3001
  js_small : SmallJs W.js
  js_sorted : List.IsChain (fun a b : ℕ × ℕ => a.1 ≤ b.1) W.js
  js_le : ∀ jp ∈ W.js, ((jp.1 - 1 : ℕ) : ℝ) ≤ 2 * (W.t0 * W.Z)
  js_Z : ∀ jp ∈ W.js, jp.1 ≤ W.Z + 1
  t0_ok : t0Chk (634 / 100000) W.t0 W.zl = true
  K_ge : (W.Z : ℤ) + 1 ≤ W.K
  slack : ∀ a : ℝ, (W.zb : ℝ) / (W.Z * (1 - 1 / 2000)) ≤ a → smallSlack a W.js ≤ 0
  Tg_nonneg : 0 ≤ W.Tg
  tab : ∀ z, Real.exp 20 ≤ z → Real.log z ≤ W.zl → tabs (realPItems z W.Z W.js) true W.K.toNat ≤ (W.Tg : ℝ)
  mom0 : ∀ z y : ℝ, Real.exp 20 ≤ z → Real.log z ≤ y → (W.zb : ℝ) ≤ y → y ≤ W.zl →
    M true W.K ((realPItems z W.Z W.js).map (scale (uw 0))) ≤
      Real.exp (y / (W.Z * (1 - 1 / 2000)) * W.K) * (W.m0 : ℝ)
  momH : ∀ z y : ℝ, Real.exp 20 ≤ z → Real.log z ≤ y → (W.zb : ℝ) ≤ y → y ≤ W.zl →
    M true W.K ((realPItems z W.Z W.js).map (scale (uw 1))) ≤
      Real.exp (1 / 2 * y / (W.Z * (1 - 1 / 2000)) * W.K) * (W.mh : ℝ)
  mom1 : ∀ z, Real.exp 20 ≤ z → Real.log z ≤ W.zl →
    M true W.K ((realPItems z W.Z W.js).map (scale (uw 2))) ≤ (W.m1 : ℝ)
  m0_nonneg : 0 ≤ W.m0
  mh_nonneg : 0 ≤ W.mh

end SwSegN

/-- `α(b) = b/(4536 (1 - η))`: the support factor and moment exponent at `log N = b`. -/
noncomputable def alphaN (b : ℝ) : ℝ := b / (4536 * (1 - 1 / 2000))

/-- The scaled switched constant on a piece `[a', b']`: the switched bound is `swHiN · X · V_N(Zc)`. -/
noncomputable def swHiN (S : OrdSeg) (W : SwSegN) (d : SegData) (e0 N : ℕ) (a' b' : ℝ)
    (rS ℓS : CoarseWindowU → ℝ) (nbS : CoarseWindowU → ℕ) : ℝ :=
  ((2 * b' / S.v) * Real.exp (W.Z * Real.log N / 4536 - 1 / 1000 - a') +
      (1 + (W.Tg : ℝ)) * ((Real.exp ((edgeU e0 (Real.log N) : ℝ) / 100000) - 1) /
        (Real.exp ((edgeU e0 (Real.log N) : ℝ) / 100000) - 2)) *
        RVexpr (Real.log (S.Zs N)) (W.Z * Real.log N / 4536 - 1 / 1000) b' * ((d.MN : ℝ) / (F : ℝ) ^ 3) +
      (2 * a' * Real.exp (-a' / 2) / S.v) *
        ((segWins d.y d.es (Real.log N)).map fun w => (1 / (w.facDen : ℝ)) *
          winE (winH ((w.qLoU : ℝ) / 100000) ((w.qHiU : ℝ) / 100000))
            (Real.exp ((w.qHiU : ℝ) / 100000))
            (winH ((w.rLoU : ℝ) / 100000) ((w.rHiU : ℝ) / 100000))
            (Real.exp ((w.rHiU : ℝ) / 100000))
            (envC w b' (rS w) (ℓS w) (nbS w)) (envS w (rS w) (ℓS w) (nbS w))
            (envS w (rS w) (ℓS w) (nbS w))
            (Real.exp (alphaN b' * W.K) * (W.m0 : ℝ)) (Real.exp (1 / 2 * alphaN b' * W.K) * (W.mh : ℝ))
            (W.m1 : ℝ)
            (alphaN b' * W.K)).sum)

lemma y_div (Z : ℕ) (hZ : (0 : ℝ) < Z) (L : ℝ) :
    Z * L / 4536 / (Z * (1 - 1 / 2000)) = alphaN L := by
  unfold alphaN; field_simp

/-- **The scaled switched bound on a piece `[a', b']` of a segment.** -/
theorem switched_N (hGRH : CitedPremises.UpstreamGRHPremise) (hU : PSumUp) (hLow : PSumLow)
    (hL : LabelPremise) (hP : T0Premise)
    {S : OrdSeg} (hS : S.Base) {W : SwSegN} (hW : W.Valid)
    {d : SegData} (hside : segSide d = true) (hsum : SumOK d) {e0 : ℕ} {rest : List ℕ}
    (hw : winCheck d e0 rest = true) (hord : ordCheck d e0 S.Z S.Yc = true)
    (hL0 : (d.L0 : ℝ) / F ≤ S.L1) (hL1 : S.Λ * S.L1 ≤ (d.L1 : ℝ) / F)
    (hzs : (W.Z : ℝ) * S.L1 / 4536 + 1 / 100 ≤ (d.y : ℝ) / F * S.L1)
    (hzb : (W.zb : ℝ) ≤ W.Z * S.L1 / 4536) (hzl : (W.Z : ℝ) * (S.Λ * S.L1) / 4536 ≤ W.zl)
    (hzz : (S.Z : ℝ) * S.L1 + 4536 / 1000 ≤ W.Z * S.L1) (hls : 20 + 1 / 1000 ≤ (W.Z : ℝ) * S.L1 / 4536)
    {a' b' : ℝ} (ha' : S.L1 ≤ a') (hb' : b' ≤ S.Λ * S.L1)
    {N : ℕ} (heven : Even N) (hN1 : a' ≤ Real.log N) (hN2 : Real.log N ≤ b')
    (rS ℓS : CoarseWindowU → ℝ) (nbS : CoarseWindowU → ℕ)
    (hbins : ∀ w ∈ segWins d.y d.es (Real.log N), 0 ≤ rS w ∧ 0 < ℓS w ∧ 1 ≤ rS w + (nbS w - 1) * ℓS w) :
    switchedTripleSum .linear N (S.Zs N) (Real.exp ((edgeU d.y (Real.log N) : ℝ) / 100000)) ≤
      swHiN S W d e0 N a' b' rS ℓS nbS * (modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N)) := by
  have hN1' : S.L1 ≤ Real.log N := ha'.trans hN1
  have hN2' : Real.log N ≤ S.Λ * S.L1 := hN2.trans hb'
  have C := OrdSeg.ctx hP hS hN1' hN2'
  have hL42 := hS.L1_ge
  have hN0 : 0 < N := C.N_pos
  have h0 : (d.L0 : ℝ) / F ≤ Real.log N := hL0.trans hN1'
  have h1 : Real.log N ≤ (d.L1 : ℝ) / F := hN2'.trans hL1
  set L := Real.log N with hLdef
  set logZs : ℝ := W.Z * L / 4536 - 1 / 1000 with hlogZs
  have hZw : (0 : ℝ) < W.Z := by exact_mod_cast hW.Z_pos
  have hZc0 : 0 < S.Zs N := by
    have := OrdSeg.Zs_ge (S := S) N
    have : (2 : ℝ) ≤ Real.exp (S.Z * L / 4536) - 1 := by
      have := C.z_ge
      have h20 : (3 : ℝ) ≤ Real.exp 20 := by
        have := Real.add_one_le_exp (20 : ℝ); linarith
      linarith
    linarith
  have hzc := zU_le_log_ordZ hord h0
  have hgap : (S.Z : ℝ) * L + 4536 / 1000 ≤ W.Z * L := by
    have hd : (0 : ℝ) ≤ W.Z - S.Z := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hN1' hd]
  have hzls : Real.log (S.Zs N) ≤ logZs := by
    have hle : S.Zs N ≤ Real.exp (S.Z * L / 4536) := by
      unfold OrdSeg.Zs
      have h2 : 1 ≤ ⌈Real.exp (S.Z * L / 4536)⌉₊ := Nat.one_le_iff_ne_zero.2 (by
        intro h; rw [Nat.ceil_eq_zero] at h; linarith [Real.exp_pos (S.Z * L / 4536)])
      rw [Nat.cast_sub h2, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (Real.exp_pos (S.Z * L / 4536)).le]
    refine (Real.log_le_log hZc0 hle).trans ?_
    rw [Real.log_exp, hlogZs]
    linarith
  have hzs' : logZs ≤ (edgeU d.y L : ℝ) / 100000 - 1 / 100 := by
    have := edgeU_ge d.y L
    have hc : (0 : ℝ) ≤ (d.y : ℝ) / F - W.Z / 4536 := by
      by_contra hneg
      nlinarith [not_le.1 hneg]
    have := mul_le_mul_of_nonneg_left hN1' hc
    rw [hlogZs]; nlinarith
  -- the switched items
  have hls20 : 20 ≤ logZs := by
    rw [hlogZs]
    have := mul_le_mul_of_nonneg_left hN1' hZw.le
    nlinarith
  set y : ℝ := W.Z * L / 4536 with hy
  set z : ℝ := (((⌊Real.exp logZs⌋₊ + 1 : ℕ) : ℝ)) with hz
  have hz1 : Real.exp 20 ≤ z := (Real.exp_le_exp.2 hls20).trans (exp_le_floor_succ _)
  have hzy : Real.log z ≤ y := (log_floor_succ_le hls20).trans (by rw [hlogZs]; linarith)
  have hyb : (W.zb : ℝ) ≤ y := hzb.trans (by
    have := mul_le_mul_of_nonneg_left hN1' hZw.le
    rw [hy]; linarith)
  have hyl : y ≤ W.zl := le_trans (by
    have := mul_le_mul_of_nonneg_left hN2' hZw.le
    rw [hy]; linarith) hzl
  have hz2 : Real.log z ≤ W.zl := hzy.trans hyl
  have hZs : ∀ r : ℕ, (r : ℝ) ≤ Real.exp logZs ↔ (r : ℝ) < z := floor_iff (Real.exp_pos _).le
  have H := itemHyp_real (N := N) heven hz1 hW.Z_pos hW.Z_le hW.js_small hZs
  have ht := t0_ge_chk hP hW.t0_ok hz1 hz2
  have hay : y / (W.Z * (1 - 1 / 2000)) = alphaN L := y_div W.Z hZw L
  have hab : alphaN L ≤ alphaN b' := by unfold alphaN; gcongr
  have hslack : smallSlack (y / (W.Z * (1 - 1 / 2000))) W.js ≤ 0 :=
    hW.slack _ (div_le_div_of_nonneg_right hyb (by positivity))
  have hR : y / (W.Z * (1 - 1 / 2000)) * W.K + smallSlack (y / (W.Z * (1 - 1 / 2000))) W.js ≤
      y / (W.Z * (1 - 1 / 2000)) * W.K := by linarith
  have Cs := costHyp_real hL hz1 hW.Z_pos hW.Z_le hzy hW.js_small hW.js_sorted ht hW.js_le hW.js_Z
    hW.K_ge hR
  have hK0 : (0 : ℝ) ≤ W.K := by
    have := hW.K_ge
    have : (0 : ℤ) ≤ W.K := by omega
    exact_mod_cast this
  have ha0 : 0 ≤ alphaN L := by rw [← hay]; exact Cs.a_nonneg
  have hm0 := hW.mom0 z y hz1 hzy hyb hyl
  have hmh := hW.momH z y hz1 hzy hyb hyl
  rw [hay] at hm0
  rw [mul_div_assoc, hay] at hmh
  have hm0' : M true W.K ((realPItems z W.Z W.js).map (scale (uw 0))) ≤
      Real.exp (alphaN b' * W.K) * (W.m0 : ℝ) :=
    hm0.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab hK0))
      (by exact_mod_cast hW.m0_nonneg))
  have hmh' : M true W.K ((realPItems z W.Z W.js).map (scale (uw 1))) ≤
      Real.exp (1 / 2 * alphaN b' * W.K) * (W.mh : ℝ) :=
    hmh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (by linarith) hK0)) (by exact_mod_cast hW.mh_nonneg))
  have hb := switched_segment_common hGRH hU hLow hside hsum hw heven hN0 h0 h1
    (a := a') (b := b') (v := S.v) (logZs := logZs) hZc0 hzc (by linarith) hN1 hN2
    (OrdSeg.v_pos hS) (OrdSeg.v_le hS heven C) hzs' hzls (primeList_delN H) (prob_delN H) W.K
    (hset_delN H (Real.exp_pos _).le) (hz_delN H) (by have : (0:ℝ) ≤ W.Tg := by exact_mod_cast hW.Tg_nonneg
                                                      linarith)
    (delMass_delN H (hW.tab z hz1 hz2)) rS ℓS nbS hbins
    ((mom_delN H 0 true W.K).trans hm0') ((mom_delN H 1 true W.K).trans hmh')
    ((mom_delN H 2 true W.K).trans (hW.mom1 z hz1 hz2))
    (mul_nonneg (ha0.trans hab) hK0)
    (fun dd hd hwt => (supp_delN H Cs dd hd hwt).trans (by
      rw [hay]; exact mul_le_mul_of_nonneg_right hab hK0))
  unfold swHiN
  exact hb

end ChenRay.Switched
