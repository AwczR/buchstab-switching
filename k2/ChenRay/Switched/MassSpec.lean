import ChenRay.Switched.MassCert
import ChenRay.Switched.MassWin

/-!
# The mass bound from a window specification

A window specification `s : WSpec` fixes the facDen `f`, the lattice cells `i ∈ [iq0, iq0+nq)`,
`j ∈ [ir0, ir0+nr)` (cell `i` is `(i·h·L, (i+1)·h·L + 2·10⁻⁵]`, `h = hg/F`) and the slopes
`σp = sp/F`, `σh = sh/F` of the `s`-range. A window `w` matches `s` at `L` (`WinRel`) when its
`q`, `r` ranges lie in the cells and `σp L - ap ≤ tp ≤ σp L - bp`, `σh L + ah ≤ th ≤ σh L + bh`.

`spec_mass_le`: then `2L · winMassL w (cells) (cells) L ≤ specVal s / F³`, where
`specVal = tri A B G` (`A`, `B`: the `hN` table, `G`: the `gN` values) is a natural that the kernel
evaluates (`tri_eq_dotx`).

`coarseWindowMass_le_spec`: for windows matching a list of specifications,
`log N · coarseWindowMass N wins ≤ (Σ_s specVal s/(f_s F³)) · N/2`.
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs Finset Fx
open scoped Classical

/-- Lattice cell `i`. -/
noncomputable def cellAt (hg : ℕ) (L : ℝ) (i : ℕ) : ℝ × ℝ :=
  ((i : ℝ) * ((hg : ℝ) / F) * L, ((i : ℝ) + 1) * ((hg : ℝ) / F) * L + 2 / 100000)

structure WSpec where
  f : ℕ
  iq0 : ℕ
  nq : ℕ
  ir0 : ℕ
  nr : ℕ
  sp : ℕ
  sh : ℕ
  deriving DecidableEq, Repr

noncomputable def qCells (hg : ℕ) (L : ℝ) (s : WSpec) : List (ℝ × ℝ) :=
  (List.range' s.iq0 s.nq).map (cellAt hg L)
noncomputable def rCells (hg : ℕ) (L : ℝ) (s : WSpec) : List (ℝ × ℝ) :=
  (List.range' s.ir0 s.nr).map (cellAt hg L)

def Alist (L0 L1 hg : ℕ) (s : WSpec) : List ℕ := (List.range' s.iq0 s.nq).map fun i => hN i L0 L1 hg
def Blist (L0 L1 hg : ℕ) (s : WSpec) : List ℕ := (List.range' s.ir0 s.nr).map fun i => hN i L0 L1 hg
def Glist (L0 L1 hg : ℕ) (s : WSpec) : List ℕ :=
  (List.range' (s.iq0 + s.ir0) (s.nq + s.nr)).map fun k => gN L0 L1 s.sp s.sh (k * hg) ((k + 2) * hg)

/-- The natural bound of `F³ · 2L · winMassL`. -/
def specVal (L0 L1 hg : ℕ) (s : WSpec) : ℕ := tri (Alist L0 L1 hg s) (Blist L0 L1 hg s) (Glist L0 L1 hg s)

/-- Checkable side conditions of a specification. -/
def SpecOK (L0 L1 hg : ℕ) (s : WSpec) : Prop :=
  1 ≤ s.iq0 ∧ 1 ≤ s.ir0 ∧ 1 ≤ s.nq ∧ 1 ≤ s.nr ∧ s.sp ≤ s.sh ∧ 0 < s.f ∧ L0 ≤ L1 ∧
    60 * F * F + apN * F ≤ s.sp * L0 ∧ 19 * F * F ≤ s.iq0 * hg * L0 ∧ 19 * F * F ≤ s.ir0 * hg * L0

instance (L0 L1 hg : ℕ) (s : WSpec) : Decidable (SpecOK L0 L1 hg s) := by
  unfold SpecOK; infer_instance

/-- A window matching a specification at `L`. -/
def WinRel (hg : ℕ) (L : ℝ) (s : WSpec) (w : CoarseWindowU) : Prop :=
  w.facDen = s.f ∧
  (s.iq0 : ℝ) * ((hg : ℝ) / F) * L ≤ (w.qLoU : ℝ) / 100000 ∧
  (w.qHiU : ℝ) / 100000 ≤ ((s.iq0 : ℝ) + s.nq) * ((hg : ℝ) / F) * L + 2 / 100000 ∧
  (s.ir0 : ℝ) * ((hg : ℝ) / F) * L ≤ (w.rLoU : ℝ) / 100000 ∧
  (w.rHiU : ℝ) / 100000 ≤ ((s.ir0 : ℝ) + s.nr) * ((hg : ℝ) / F) * L + 2 / 100000 ∧
  (s.sp : ℝ) / F * L - (apN : ℝ) / F ≤ wTp w ∧ wTp w ≤ (s.sp : ℝ) / F * L - (bpN : ℝ) / F ∧
  (s.sh : ℝ) / F * L + (ahN : ℝ) / F ≤ wTh w ∧ wTh w ≤ (s.sh : ℝ) / F * L + (bhN : ℝ) / F

lemma H60_of {L0 sp : ℕ} (h : 60 * F * F + apN * F ≤ sp * L0) : H60 L0 sp := by
  have hF := F_pos
  unfold H60
  have h' : (60 * F * F + apN * F : ℝ) ≤ sp * L0 := by exact_mod_cast h
  have e : (sp : ℝ) / F * ((L0 : ℝ) / F) - (apN : ℝ) / F = (sp * L0 - apN * F) / (F * F) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]; linarith

lemma ge19_of {i hg L0 : ℕ} (h : 19 * F * F ≤ i * hg * L0) {L : ℝ} (hL : (L0 : ℝ) / F ≤ L) :
    19 ≤ (i : ℝ) * ((hg : ℝ) / F) * L := by
  have hF := F_pos
  have h' : (19 * F * F : ℝ) ≤ i * hg * L0 := by exact_mod_cast h
  have e : (i : ℝ) * ((hg : ℝ) / F) * ((L0 : ℝ) / F) = i * hg * L0 / (F * F) := by
    field_simp
  have h2 : 19 ≤ (i : ℝ) * ((hg : ℝ) / F) * ((L0 : ℝ) / F) := by
    rw [e, le_div_iff₀ (by positivity)]; linarith
  have : (i : ℝ) * ((hg : ℝ) / F) * ((L0 : ℝ) / F) ≤ (i : ℝ) * ((hg : ℝ) / F) * L :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  linarith

lemma hu0_of {i hg L0 : ℕ} (h : 19 * F * F ≤ i * hg * L0) : 2 * F ≤ i * hg * L0 / F := by
  have hFp : 0 < F := by unfold F; positivity
  rw [Nat.le_div_iff_mul_le hFp]
  calc 2 * F * F ≤ 19 * F * F := by
        apply Nat.mul_le_mul_right; omega
    _ ≤ _ := h

lemma harmErrHi_nonneg {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : 0 ≤ harmErrHi u v := by
  unfold harmErrHi
  have h1 : (v + 6) * Real.exp (-(v / 2)) ≤ (u + 6) * Real.exp (-(u / 2)) := by
    have he : Real.exp (-(v / 2)) = Real.exp (-(u / 2)) * Real.exp (-((v - u) / 2)) := by
      rw [← Real.exp_add]; ring_nf
    rw [he]
    have hx : 1 + (v - u) / 2 ≤ Real.exp ((v - u) / 2) := by
      have := Real.add_one_le_exp ((v - u) / 2); linarith
    have hk : (v + 6) * Real.exp (-((v - u) / 2)) ≤ u + 6 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      nlinarith
    calc (v + 6) * (Real.exp (-(u / 2)) * Real.exp (-((v - u) / 2)))
        = Real.exp (-(u / 2)) * ((v + 6) * Real.exp (-((v - u) / 2))) := by ring
      _ ≤ Real.exp (-(u / 2)) * (u + 6) := mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
      _ = _ := by ring
  have h2 : (u + 6) * Real.exp (-(u / 2)) ≤ (3 * u + 6) * Real.exp (-(u / 2)) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have h3 : 0 ≤ 6 / (u * Real.exp u) := by positivity
  nlinarith

lemma winH_nonneg {u v : ℝ} (hu : 0 < u) : 0 ≤ winH u v := by
  unfold winH
  split_ifs with h
  · have hl : 0 ≤ Real.log (v / u) := Real.log_nonneg (by rw [le_div_iff₀ hu]; linarith)
    have hv : 0 < v := lt_of_lt_of_le hu h
    have he : 0 ≤ winHErr u v := by
      unfold winHErr
      refine le_min (harmErrHi_nonneg hu h) (le_min (by positivity) ?_)
      have : 0 ≤ (v - u) * (u + 1) * Real.exp (-u / 2) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
      have : 0 ≤ u * Real.exp (-u / 2) + v * Real.exp (-v / 2) := by
        have : 0 < v := lt_of_lt_of_le hu h
        positivity
      positivity
    linarith
  · exact le_rfl

/-- The pair bound for lattice cells. -/
lemma pair_cell_le {hg L0 L1 : ℕ} {s : WSpec} (hok : SpecOK L0 L1 hg s) {L : ℝ}
    (h0 : (L0 : ℝ) / F ≤ L) (h1 : L ≤ (L1 : ℝ) / F) {w : CoarseWindowU} (hw : WinRel hg L s w)
    (i j : ℕ) :
    2 * L * cellG L w (cellAt hg L i) (cellAt hg L j) ≤
      (gN L0 L1 s.sp s.sh ((i + j) * hg) ((i + j + 2) * hg) : ℝ) / F := by
  obtain ⟨_, _, _, _, hsp, _, hL01, h60, _, _⟩ := hok
  obtain ⟨_, _, _, _, _, htpLo, htpHi, hthLo, hthHi⟩ := hw
  have hF := F_pos
  have hL0pos : 0 < L0 := by
    rcases Nat.eq_zero_or_pos L0 with h | h
    · rw [h, Nat.mul_zero] at h60
      have : 0 < 60 * F * F := by unfold F; positivity
      omega
    · exact h
  refine le_trans ?_ (gN_sound (k1 := (i + j) * hg) (k2 := (i + j + 2) * hg) hL01 hsp (H60_of h60))
  refine cellG_env w (by positivity) h0 h1 (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast hsp) hF.le) (by positivity) (by positivity)
    (by have := H60_of h60; unfold H60 at this; linarith) htpLo htpHi hthLo hthHi ?_ ?_
  · unfold cellAt; push_cast; ring_nf; exact le_rfl
  · unfold cellAt; push_cast
    have := e2N_ge
    have e : ((i : ℝ) + j + 2) * hg / F * L =
        ((i : ℝ) + 1) * ((hg : ℝ) / F) * L + ((j : ℝ) + 1) * ((hg : ℝ) / F) * L := by ring
    linarith

end ChenRay.Switched
