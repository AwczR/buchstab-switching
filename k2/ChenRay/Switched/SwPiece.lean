import ChenRay.Switched.SwBoxSound

/-!
# The rational switched constant of a piece

For a piece `[aq, bq]` of a segment, `pieceVal` is a rational upper bound for `swHiN` at every `N` with
`aq ≤ log N ≤ bq` (`piece_sound`), once `pieceChk` passes: the window boxes and their log witnesses
(`box_sound`), the edge intervals (`edgeU_mem`, `bUof_mem`), and the `T1`, `T2` terms (`rv_le`).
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

/-- The rational data of a segment used by the switched certificate. -/
structure SwCertQ where
  SZ : ℕ
  v : ℚ
  Zw : ℕ
  K : ℕ
  Tg : ℚ
  m0 : ℚ
  mh : ℚ
  m1 : ℚ
  MN : ℕ
  y : ℕ
  es : List ℕ
  e0 : ℕ

/-- A piece `[aq, bq]`: edge intervals and per-box log witnesses. -/
structure SwPieceQ where
  aq : ℚ
  bq : ℚ
  eI : List (ℕ × ℕ)
  e0lo : ℕ
  yI : ℕ × ℕ
  bI : ℕ × ℕ
  wts : List (ℚ × ℚ × ℚ)

def alphaNQ (b : ℚ) : ℚ := b / (4536 * (1 - 1 / 2000))

namespace SwPieceQ

variable (C : SwCertQ) (P : SwPieceQ)

def Iq : ℚ := alphaNQ P.bq * C.K
def M0q : ℚ := eUp (P.Iq C) * C.m0
def MHq : ℚ := eUp (P.Iq C / 2) * C.mh
def boxes : List WBox := famBoxes (consP P.eI) P.yI P.bI
def T3 : ℚ :=
  ((P.boxes.zip P.wts).map fun Bw => boxQ Bw.1 Bw.2 (P.M0q C) (P.MHq C) C.m1 (P.Iq C) P.bq).sum
def pre : ℚ := 2 * P.aq / (C.v * eLo (P.aq / 2))
def T1 : ℚ := 2 * P.bq / C.v * (1 / eLo (P.aq - C.Zw * P.bq / 4536))
def uL : ℚ := C.SZ * P.aq / 4536 - 1 / 1000000
def uH : ℚ := C.SZ * P.bq / 4536
def vH : ℚ := C.Zw * P.bq / 4536
def eu : ℚ := eNeg (P.uL C / 2)
def R : ℚ := C.SZ * P.aq / (C.Zw * P.aq - 4536 / 1000)
def h1 : ℚ := 199 / 5000 * (3 * P.uH C + 6) * P.eu C + 6 * P.eu C ^ 2 / P.uL C + 148 / 1000 * P.eu C +
  2 * (10 + P.vH C / 3) * P.eu C ^ 2
def h2 : ℚ := P.bq / P.uL C * (P.eu C ^ 2 / (1 - 2 * P.eu C ^ 2))
def El : ℚ := eLo (U P.e0lo)
def T2 : ℚ := (1 + C.Tg) * (1 + 1 / (P.El - 2)) * P.R C * eUp (P.h1 C) * eUp (P.h2 C) * (C.MN / (F : ℚ) ^ 3)

/-- **The rational switched constant of a piece.** -/
def val : ℚ := P.T1 C + P.T2 C + P.pre C * P.T3 C

/-- The edge conditions of an interval `I` for the edge fraction `e/F` over `[aq, bq]`. -/
def edgeOK (e : ℕ) (I : ℕ × ℕ) : Bool :=
  decide (1 ≤ I.1 ∧ ((I.1 - 1 : ℕ) : ℚ) < (e : ℚ) / F * P.aq * 100000 ∧
    (e : ℚ) / F * P.bq * 100000 ≤ I.2)

/-- The conditions of `piece_sound`. -/
def chk : Bool :=
  decide (0 < P.aq ∧ P.aq ≤ P.bq ∧ P.wts.length = P.boxes.length ∧ P.eI.length = C.es.length ∧
    3 * P.yI.2 + 1 ≤ P.bI.1 ∧ 2 ≤ P.bI.1 ∧ 1 ≤ P.bI.2 ∧ ((P.bI.1 - 2 : ℕ) : ℚ) < P.aq * 100000 ∧
    P.bq * 100000 + 1 ≤ P.bI.2 ∧
    1 ≤ P.e0lo ∧ ((P.e0lo - 1 : ℕ) : ℚ) < (C.e0 : ℚ) / F * P.aq * 100000 ∧
    0 < C.v ∧ 0 < eLo (P.aq / 2) ∧ 0 ≤ P.aq - C.Zw * P.bq / 4536 ∧
    0 < eLo (P.aq - C.Zw * P.bq / 4536) ∧ 2 < P.El ∧ 20 ≤ P.uL C ∧ 0 < eLo (P.uL C / 2) ∧
    2 * P.eu C ^ 2 < 1 ∧ 4536 / 1000 < C.Zw * P.aq ∧ 0 ≤ P.h1 C ∧ P.h1 C ≤ 256 ∧ 0 ≤ P.h2 C ∧
    P.h2 C ≤ 256 ∧ P.Iq C ≤ 256 ∧ 0 ≤ C.m0 ∧ 0 ≤ C.mh ∧ 0 ≤ C.m1 ∧ 0 ≤ C.Tg ∧ 0 ≤ P.T3 C) &&
  P.edgeOK C.y P.yI && (C.es.zip P.eI).all (fun eI => P.edgeOK eI.1 eI.2) &&
  (P.boxes.zip P.wts).all (fun Bw => boxChk Bw.1 Bw.2 P.bq)

end SwPieceQ

end ChenRay.Switched
