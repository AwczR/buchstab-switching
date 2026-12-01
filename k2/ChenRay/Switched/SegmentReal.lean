import ChenRay.Switched.RealData

/-!
# The switched bound of a segment with the real items (item 3)

`switched_real` closes every item hypothesis of `switched_segment_common` for the real switched items
`LN = delN N (realPItems z W.Z W.js)`, `z = ⌊exp logZs⌋₊ + 1`, `logZs = W.Z · L1 / 4536` (the switched
sieve level `Zs h`, `h = L1/1512`, `W.Z = 3 Zs`), at the ordinary segment's sieve level
`Zc = S.Zs N = ⌈exp(S.Z log N/4536)⌉₊ - 1` and with the ordinary volume bound `v = S.v ≤ V_N(Zc)`:

  `switchedTripleSum .linear N Zc Y_sw ≤ swHi · X · V_N(Zc)`,

the same `X · V_N(Zc)` as the ordinary side's `X · V_N(Zc) · ordLo ≤ ordinaryScore N Zc Y`
(`OSegQ.ordinary_of_cert`), and `Y_sw = exp(yU/10⁵) < exp(Yc log N/1512)` (`switched_real_Y`).

The switched data of a segment are an `SwSeg` (cells `Z`, small primes `js`, `zl`, `t0`, capacity `K`,
mass gap `Tg`, moment bounds `M0 MH M1`); `SwSeg.Valid` lists its obligations, each discharged per segment
by the packed data (`Ray/Packed/SegW..`, `Ray/Mom/W..`) and kernel checks (`Switched/Real/R..`).
-/

namespace ChenRay.Switched

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support ChenRay.Errors ChenRay.Labels
  BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs Finset Fx
open scoped Classical

/-- The switched sieve's data of a segment. -/
structure SwSeg where
  Z : ℕ
  js : List (ℕ × ℕ)
  zl : ℚ
  t0 : ℚ
  K : ℤ
  Tg : ℝ
  M0 : ℝ
  MH : ℝ
  M1 : ℝ

namespace SwSeg

variable (W : SwSeg)

/-- Cost-to-log factor `a = zl / (Z (1 - η))`; the support bound is `a K`. -/
noncomputable def a : ℝ := (W.zl : ℝ) / (W.Z * (1 - 1 / 2000))

/-- The obligations of the switched data (none depends on `N`). -/
structure Valid : Prop where
  Z_pos : 0 < W.Z
  Z_le : W.Z + 2 ≤ 3001
  js_small : SmallJs W.js
  js_sorted : List.IsChain (fun a b : ℕ × ℕ => a.1 ≤ b.1) W.js
  js_le : ∀ jp ∈ W.js, ((jp.1 - 1 : ℕ) : ℝ) ≤ 2 * (W.t0 * W.Z)
  js_Z : ∀ jp ∈ W.js, jp.1 ≤ W.Z + 1
  t0_ok : t0Chk (634 / 100000) W.t0 W.zl = true
  K_ge : (W.Z : ℤ) + 1 ≤ W.K
  slack : smallSlack W.a W.js ≤ 0
  Tg_nonneg : 0 ≤ W.Tg
  tab : ∀ z, Real.exp 20 ≤ z → Real.log z ≤ W.zl → tabs (realPItems z W.Z W.js) true W.K.toNat ≤ W.Tg
  mom0 : ∀ z, Real.exp 20 ≤ z → Real.log z ≤ W.zl → z ≤ Real.exp 54 →
    M true W.K ((realPItems z W.Z W.js).map (scale (uw 0))) ≤ W.M0
  momH : ∀ z, Real.exp 20 ≤ z → Real.log z ≤ W.zl → z ≤ Real.exp 54 →
    M true W.K ((realPItems z W.Z W.js).map (scale (uw 1))) ≤ W.MH
  mom1 : ∀ z, Real.exp 20 ≤ z → Real.log z ≤ W.zl → z ≤ Real.exp 54 →
    M true W.K ((realPItems z W.Z W.js).map (scale (uw 2))) ≤ W.M1

end SwSeg

/-- `log (⌊exp x⌋₊ + 1) ≤ x + 1/1000` for `x ≥ 20`. -/
lemma log_floor_succ_le {x : ℝ} (hx : 20 ≤ x) :
    Real.log (((⌊Real.exp x⌋₊ + 1 : ℕ) : ℝ)) ≤ x + 1 / 1000 := by
  have he : (0 : ℝ) < Real.exp x := Real.exp_pos x
  have h1 : (((⌊Real.exp x⌋₊ + 1 : ℕ) : ℝ)) ≤ Real.exp x + 1 := by
    push_cast; linarith [Nat.floor_le he.le]
  have h20 : (1 : ℝ) ≤ Real.exp x / 1000 := by
    have : (1000 : ℝ) ≤ Real.exp x := by
      have := Real.add_one_le_exp x
      have h3 : Real.exp 7 ≤ Real.exp x := Real.exp_le_exp.2 (by linarith)
      have h4 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
      have h5 := Real.exp_one_gt_d9
      have h6 : (1000 : ℝ) ≤ Real.exp 1 ^ 7 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h5.le 7)
      linarith
    linarith
  have h2 : Real.exp x + 1 ≤ Real.exp (x + 1 / 1000) := by
    rw [Real.exp_add]
    have := Real.add_one_le_exp (1 / 1000 : ℝ)
    nlinarith
  have hpos : (0 : ℝ) < (((⌊Real.exp x⌋₊ + 1 : ℕ) : ℝ)) := by positivity
  calc Real.log (((⌊Real.exp x⌋₊ + 1 : ℕ) : ℝ)) ≤ Real.log (Real.exp (x + 1 / 1000)) :=
        Real.log_le_log hpos (h1.trans h2)
    _ = x + 1 / 1000 := Real.log_exp _

lemma exp_le_floor_succ (x : ℝ) : Real.exp x ≤ (((⌊Real.exp x⌋₊ + 1 : ℕ) : ℝ)) := by
  push_cast; exact (Nat.lt_floor_add_one _).le

lemma edgeU_ge (e : ℕ) (L : ℝ) : (e : ℝ) / F * L ≤ (edgeU e L : ℝ) / 100000 := by
  unfold edgeU
  rw [le_div_iff₀ (by norm_num)]
  exact Nat.le_ceil _

/-- The switched constant `swHi` of a segment: the switched bound is `swHi · X · V_N(Zc)`. -/
noncomputable def swHi (S : OrdSeg) (W : SwSeg) (d : SegData) (e0 N : ℕ)
    (rS ℓS : CoarseWindowU → ℝ) (nbS : CoarseWindowU → ℕ) : ℝ :=
  ((2 * (S.Λ * S.L1) / S.v) * Real.exp (W.Z * S.L1 / 4536 - S.L1) +
      (1 + W.Tg) * ((Real.exp ((edgeU e0 (Real.log N) : ℝ) / 100000) - 1) /
        (Real.exp ((edgeU e0 (Real.log N) : ℝ) / 100000) - 2)) *
        RVexpr (Real.log (S.Zs N)) (W.Z * S.L1 / 4536) (S.Λ * S.L1) * ((d.MN : ℝ) / (F : ℝ) ^ 3) +
      (2 * S.L1 * Real.exp (-S.L1 / 2) / S.v) *
        ((segWins d.y d.es (Real.log N)).map fun w => (1 / (w.facDen : ℝ)) *
          winE (winH ((w.qLoU : ℝ) / 100000) ((w.qHiU : ℝ) / 100000))
            (Real.exp ((w.qHiU : ℝ) / 100000))
            (winH ((w.rLoU : ℝ) / 100000) ((w.rHiU : ℝ) / 100000))
            (Real.exp ((w.rHiU : ℝ) / 100000))
            (envC w (S.Λ * S.L1) (rS w) (ℓS w) (nbS w)) (envS w (rS w) (ℓS w) (nbS w))
            (envS w (rS w) (ℓS w) (nbS w)) W.M0 W.MH W.M1 (W.a * W.K)).sum)

/-- **The switched bound of a segment, every item hypothesis closed.** -/
theorem switched_real (hGRH : CitedPremises.UpstreamGRHPremise) (hU : PSumUp) (hLow : PSumLow)
    (hL : LabelPremise) (hP : T0Premise)
    {S : OrdSeg} (hS : S.Valid) {W : SwSeg} (hW : W.Valid)
    {d : SegData} (hside : segSide d = true) (hsum : SumOK d) {e0 : ℕ} {rest : List ℕ}
    (hw : winCheck d e0 rest = true) (hord : ordCheck d e0 S.Z S.Yc = true)
    (hL0 : (d.L0 : ℝ) / F ≤ S.L1) (hL1 : S.Λ * S.L1 ≤ (d.L1 : ℝ) / F)
    (hzs : (W.Z : ℝ) * S.L1 / 4536 + 1 / 100 ≤ (d.y : ℝ) / F * S.L1)
    (hzl : (W.Z : ℝ) * S.L1 / 4536 + 1 / 1000 ≤ W.zl)
    (hzz : (S.Z : ℝ) * (S.Λ * S.L1) ≤ W.Z * S.L1) (hls : 20 ≤ (W.Z : ℝ) * S.L1 / 4536)
    {N : ℕ} (heven : Even N) (hN1 : S.L1 ≤ Real.log N) (hN2 : Real.log N ≤ S.Λ * S.L1)
    (rS ℓS : CoarseWindowU → ℝ) (nbS : CoarseWindowU → ℕ)
    (hbins : ∀ w ∈ segWins d.y d.es (Real.log N), 0 ≤ rS w ∧ 0 < ℓS w ∧ 1 ≤ rS w + (nbS w - 1) * ℓS w) :
    switchedTripleSum .linear N (S.Zs N) (Real.exp ((edgeU d.y (Real.log N) : ℝ) / 100000)) ≤
      swHi S W d e0 N rS ℓS nbS * (modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N)) := by
  have C := OrdSeg.ctx hP hS hN1 hN2
  have hL42 := hS.L1_ge
  have hlogN : 0 ≤ Real.log N := by linarith
  have hN0 : 0 < N := C.N_pos
  have h0 : (d.L0 : ℝ) / F ≤ Real.log N := hL0.trans hN1
  have h1 : Real.log N ≤ (d.L1 : ℝ) / F := hN2.trans hL1
  -- the levels
  set logZs : ℝ := W.Z * S.L1 / 4536 with hlogZs
  have hZw : (0 : ℝ) < W.Z := by exact_mod_cast hW.Z_pos
  have hZc0 : 0 < S.Zs N := by
    have := OrdSeg.Zs_ge (S := S) N
    have : (2 : ℝ) ≤ Real.exp (S.Z * Real.log N / 4536) - 1 := by
      have := C.z_ge
      have h20 : (3 : ℝ) ≤ Real.exp 20 := by
        have := Real.add_one_le_exp (20 : ℝ); linarith
      linarith
    linarith
  have hzc := zU_le_log_ordZ hord h0
  have hzls : Real.log (S.Zs N) ≤ logZs := by
    have hle : S.Zs N ≤ Real.exp (S.Z * Real.log N / 4536) := by
      unfold OrdSeg.Zs
      have h2 : 1 ≤ ⌈Real.exp (S.Z * Real.log N / 4536)⌉₊ := Nat.one_le_iff_ne_zero.2 (by
        intro h; rw [Nat.ceil_eq_zero] at h; linarith [Real.exp_pos (S.Z * Real.log N / 4536)])
      rw [Nat.cast_sub h2, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (Real.exp_pos (S.Z * Real.log N / 4536)).le]
    refine (Real.log_le_log hZc0 hle).trans ?_
    rw [Real.log_exp, hlogZs]
    have : (S.Z : ℝ) * Real.log N ≤ S.Z * (S.Λ * S.L1) :=
      mul_le_mul_of_nonneg_left hN2 (Nat.cast_nonneg _)
    linarith
  have hzs' : logZs ≤ (edgeU d.y (Real.log N) : ℝ) / 100000 - 1 / 100 := by
    have := edgeU_ge d.y (Real.log N)
    have hy0 : (0 : ℝ) ≤ (d.y : ℝ) / F := div_nonneg (Nat.cast_nonneg _) F_pos.le
    have := mul_le_mul_of_nonneg_left hN1 hy0
    rw [hlogZs]; linarith
  -- the switched items
  have hls20 : 20 ≤ logZs := hls
  set z : ℝ := (((⌊Real.exp logZs⌋₊ + 1 : ℕ) : ℝ)) with hz
  have hz1 : Real.exp 20 ≤ z := (Real.exp_le_exp.2 hls20).trans (exp_le_floor_succ _)
  have hz2 : Real.log z ≤ W.zl := (log_floor_succ_le hls20).trans hzl
  have hz3 : z ≤ Real.exp 54 := by
    have hc := hW.t0_ok
    unfold t0Chk at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hzl54⟩, -⟩ := hc
    have hz0 : 0 < z := lt_of_lt_of_le (Real.exp_pos 20) hz1
    rw [← Real.exp_log hz0]
    exact Real.exp_le_exp.2 (hz2.trans (by exact_mod_cast hzl54))
  have hZs : ∀ r : ℕ, (r : ℝ) ≤ Real.exp logZs ↔ (r : ℝ) < z := floor_iff (Real.exp_pos _).le
  have H := itemHyp_real (N := N) heven hz1 hW.Z_pos hW.Z_le hW.js_small hZs
  have ht := t0_ge_chk hP hW.t0_ok hz1 hz2
  have hR : W.a * W.K + smallSlack W.a W.js ≤ W.a * W.K := by linarith [hW.slack]
  have Cs := costHyp_real hL hz1 hz3 hW.Z_pos hW.Z_le hz2 hW.js_small hW.js_sorted ht hW.js_le hW.js_Z
    hW.K_ge hR
  have ha0 : 0 ≤ W.a := Cs.a_nonneg
  have hK0 : (0 : ℝ) ≤ W.K := by
    have := hW.K_ge
    have : (0 : ℤ) ≤ W.K := by omega
    exact_mod_cast this
  have hb := switched_segment_common hGRH hU hLow hside hsum hw heven hN0 h0 h1
    (a := S.L1) (b := S.Λ * S.L1) (v := S.v) (logZs := logZs) hZc0 hzc (by linarith) hN1 hN2
    (OrdSeg.v_pos hS) (OrdSeg.v_le hS heven C) hzs' hzls (primeList_delN H) (prob_delN H) W.K
    (hset_delN H (Real.exp_pos _).le) (hz_delN H) (by linarith [hW.Tg_nonneg])
    (delMass_delN H (hW.tab z hz1 hz2)) rS ℓS nbS hbins
    ((mom_delN H 0 true W.K).trans (hW.mom0 z hz1 hz2 hz3))
    ((mom_delN H 1 true W.K).trans (hW.momH z hz1 hz2 hz3))
    ((mom_delN H 2 true W.K).trans (hW.mom1 z hz1 hz2 hz3))
    (mul_nonneg ha0 hK0) (supp_delN H Cs)
  exact hb

/-- The switched `Y` is below the ordinary side's `exp(Yc log N/1512)`. -/
theorem switched_real_Y {S : OrdSeg} {d : SegData} {e0 : ℕ} (hord : ordCheck d e0 S.Z S.Yc = true)
    (hL0 : (d.L0 : ℝ) / F ≤ S.L1) {N : ℕ} (hN1 : S.L1 ≤ Real.log N) :
    Real.exp ((edgeU d.y (Real.log N) : ℝ) / 100000) < Real.exp (S.Yc * Real.log N / 1512) :=
  yU_lt_ord hord (hL0.trans hN1)

end ChenRay.Switched
