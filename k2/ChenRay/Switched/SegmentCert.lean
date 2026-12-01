import ChenRay.Switched.SegmentReal

/-!
# Kernel-checkable side conditions of `switched_real`

`switched_cert` is `switched_real` for an ordinary certificate `D : OSegQ`, with the arithmetic side
conditions in one Boolean check `swNumChk D W d` and the small-prime conditions in `jsChk`.
The per-segment files `Switched/Real/R..` instantiate it.
-/

namespace ChenRay.Switched

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support ChenRay.Errors ChenRay.Labels
  BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs Fx

/-- `j - 1 ≤ 2 t0 Z` and `j ≤ Z + 1` for every small prime. -/
def jsChk (js : List (ℕ × ℕ)) (t0 : ℚ) (Z : ℕ) : Bool :=
  js.all fun jp => decide (((jp.1 - 1 : ℕ) : ℚ) ≤ 2 * (t0 * Z)) && decide (jp.1 ≤ Z + 1)

lemma js_le_of_chk {js : List (ℕ × ℕ)} {t0 : ℚ} {Z : ℕ} (h : jsChk js t0 Z = true) :
    ∀ jp ∈ js, ((jp.1 - 1 : ℕ) : ℝ) ≤ 2 * ((t0 : ℝ) * Z) := by
  intro jp hjp
  simp only [jsChk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have := (h jp hjp).1
  exact_mod_cast this

lemma js_Z_of_chk {js : List (ℕ × ℕ)} {t0 : ℚ} {Z : ℕ} (h : jsChk js t0 Z = true) :
    ∀ jp ∈ js, jp.1 ≤ Z + 1 := by
  intro jp hjp
  simp only [jsChk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (h jp hjp).2

lemma a_ge_of_chk {W : SwSeg} {aLo : ℚ} (h : aLo ≤ W.zl / (W.Z * (1 - 1 / 2000))) :
    (aLo : ℝ) ≤ W.a := by
  unfold SwSeg.a
  have := (Rat.cast_le (K := ℝ)).2 h
  push_cast at this
  exact this

/-- The arithmetic side conditions of `switched_real`, over `ℚ`. -/
def swNumChk (D : OSegQ) (Z : ℕ) (zl : ℚ) (d : SegData) : Bool :=
  decide ((d.L0 : ℚ) / F ≤ D.L1) && decide (D.Λ * D.L1 ≤ (d.L1 : ℚ) / F) &&
  decide ((Z : ℚ) * D.L1 / 4536 + 1 / 100 ≤ (d.y : ℚ) / F * D.L1) &&
  decide ((Z : ℚ) * D.L1 / 4536 + 1 / 1000 ≤ zl) &&
  decide ((D.Z : ℚ) * (D.Λ * D.L1) ≤ Z * D.L1) && decide (20 ≤ (Z : ℚ) * D.L1 / 4536)

/-- **`switched_real` for an ordinary certificate**: the switched side of a segment at the ordinary
level `Zc = D.toSeg.Zs N`. -/
theorem switched_cert (hGRH : CitedPremises.UpstreamGRHPremise) (hU : PSumUp) (hLow : PSumLow)
    (hL : LabelPremise) (hP : T0Premise)
    {D : OSegQ} (hS : D.toSeg.Valid) {W : SwSeg} (hW : W.Valid)
    {d : SegData} (hside : segSide d = true) (hsum : SumOK d) {e0 : ℕ} {rest : List ℕ}
    (hw : winCheck d e0 rest = true) (hord : ordCheck d e0 D.Z D.Yc = true)
    (hnum : swNumChk D W.Z W.zl d = true)
    {N : ℕ} (heven : Even N) (hN1 : (D.L1 : ℝ) ≤ Real.log N) (hN2 : Real.log N ≤ (D.Λ : ℝ) * D.L1)
    (rS ℓS : CoarseWindowU → ℝ) (nbS : CoarseWindowU → ℕ)
    (hbins : ∀ w ∈ segWins d.y d.es (Real.log N), 0 ≤ rS w ∧ 0 < ℓS w ∧ 1 ≤ rS w + (nbS w - 1) * ℓS w) :
    switchedTripleSum .linear N (D.toSeg.Zs N) (Real.exp ((edgeU d.y (Real.log N) : ℝ) / 100000)) ≤
      swHi D.toSeg W d e0 N rS ℓS nbS * (modeVolumeX .linear (N : ℝ) * sieveVolume N (D.toSeg.Zs N)) ∧
    Real.exp ((edgeU d.y (Real.log N) : ℝ) / 100000) < Real.exp (D.Yc * Real.log N / 1512) := by
  simp only [swNumChk, Bool.and_eq_true, decide_eq_true_eq] at hnum
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hnum
  have c1 : (d.L0 : ℝ) / F ≤ D.toSeg.L1 := by
    have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  have c2 : D.toSeg.Λ * D.toSeg.L1 ≤ (d.L1 : ℝ) / F := by
    have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
  have c3 : (W.Z : ℝ) * D.toSeg.L1 / 4536 + 1 / 100 ≤ (d.y : ℝ) / F * D.toSeg.L1 := by
    have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
  have c4 : (W.Z : ℝ) * D.toSeg.L1 / 4536 + 1 / 1000 ≤ W.zl := by
    have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this
  have c5 : (D.toSeg.Z : ℝ) * (D.toSeg.Λ * D.toSeg.L1) ≤ W.Z * D.toSeg.L1 := by
    have := (Rat.cast_le (K := ℝ)).2 h5; push_cast at this; exact this
  have c6 : 20 ≤ (W.Z : ℝ) * D.toSeg.L1 / 4536 := by
    have := (Rat.cast_le (K := ℝ)).2 h6; push_cast at this; exact this
  exact ⟨switched_real hGRH hU hLow hL hP hS hW hside hsum hw hord c1 c2 c3 c4 c5 c6 heven hN1 hN2
    rS ℓS nbS hbins, switched_real_Y (S := D.toSeg) hord c1 hN1⟩

end ChenRay.Switched
