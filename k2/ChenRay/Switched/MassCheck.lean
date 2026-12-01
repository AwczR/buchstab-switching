import ChenRay.Switched.MassSeg
import ChenRay.Switched.Kron

/-!
# The per-segment mass certificate

A segment certificate `d : SegData` fixes `L ∈ [L0/F, L1/F]`, the lattice step `hg`, the slopes
`es` of the `q`-piece edges (`z = es₀`, …), the slope `y` of `log y`, and `MN`. `segCheck d` is a
boolean evaluated by the kernel (`decide +kernel`): the side conditions of every specification and
`Σ_s (12/f_s) · specVal s ≤ 12 · MN`, with `specVal` computed through the Kronecker form
(`specValX`, `tri_eq_dotx`).

`seg_mass_le`: then for every `N` with `L0/F ≤ log N ≤ L1/F`,
`log N · coarseWindowMass N (segWins y es (log N)) ≤ (MN / F³) · N/2`, i.e. `hmass` with
`massTot = MN/F³`.
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs Finset Fx
open scoped Classical

structure SegData where
  L0 : ℕ
  L1 : ℕ
  hg : ℕ
  y : ℕ
  es : List ℕ
  MN : ℕ
  deriving Repr

/-- `specVal` through the Kronecker substitution, with divide-and-conquer packing and extraction. -/
def specValX (L0 L1 hg : ℕ) (s : WSpec) : ℕ :=
  let A := Alist L0 L1 hg s
  let B := Blist L0 L1 hg s
  let X := A.sum * B.sum + 1
  dotD X 40 (packD X 40 A * packD X 40 B) (Glist L0 L1 hg s)

lemma specValX_eq (L0 L1 hg : ℕ) (s : WSpec) : specValX L0 L1 hg s = specVal L0 L1 hg s := by
  unfold specValX specVal
  simp only [dotD_eq, packD_eq]
  exact (tri_eq_dotx _ _ _ _ (Nat.lt_succ_self _)).symm

/-- The side conditions (everything but the sum). -/
def segSide (d : SegData) : Bool :=
  decide (0 < d.hg) && decide (d.y % 2 = 0) && decide (3 * d.y ≤ F) &&
  decide (3 * F * F ≤ (F - 3 * d.y) * d.L0 * 100000) && decide (F * F ≤ d.y * d.L0 * 100000) &&
  (consPairs d.es).all (fun p => decide (PairOK d.y p)) &&
  (segSpecs d.hg d.y d.es).all (fun s => decide (SpecOK d.L0 d.L1 d.hg s) && decide (12 % s.f = 0))

/-- The mass sum: `Σ_s (12/f_s) · specVal s ≤ 12 · MN`. -/
def SumOK (d : SegData) : Prop :=
  ((segSpecs d.hg d.y d.es).map fun s => (12 / s.f) * specVal d.L0 d.L1 d.hg s).sum ≤ 12 * d.MN

def segCheck (d : SegData) : Bool :=
  segSide d && decide (((segSpecs d.hg d.y d.es).map fun s => (12 / s.f) * specValX d.L0 d.L1 d.hg s).sum ≤ 12 * d.MN)

lemma sumOK_of_segCheck {d : SegData} (hd : segCheck d = true) : segSide d = true ∧ SumOK d := by
  simp only [segCheck, Bool.and_eq_true, decide_eq_true_eq] at hd
  refine ⟨hd.1, ?_⟩
  unfold SumOK; simpa only [specValX_eq] using hd.2

lemma sum_le_zip {L0 L1 hg : ℕ} : ∀ (specs : List WSpec) (vs : List ℕ),
    List.Forall₂ (fun s v => specValX L0 L1 hg s ≤ v) specs vs →
    (specs.map fun s => (12 / s.f) * specVal L0 L1 hg s).sum ≤
      (List.zipWith (fun s v => (12 / s.f) * v) specs vs).sum
  | [], [], _ => le_rfl
  | s :: ss, v :: vs, .cons h hr => by
    simp only [List.map_cons, List.sum_cons, List.zipWith_cons_cons]
    rw [← specValX_eq]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h) (sum_le_zip ss vs hr)

/-- The sum from per-specification values `vs` (each checked in its own declaration). -/
lemma sumOK_of_vals {d : SegData} (vs : List ℕ)
    (hvs : List.Forall₂ (fun s v => specValX d.L0 d.L1 d.hg s ≤ v) (segSpecs d.hg d.y d.es) vs)
    (h : (List.zipWith (fun s v => (12 / s.f) * v) (segSpecs d.hg d.y d.es) vs).sum ≤ 12 * d.MN) :
    SumOK d :=
  (sum_le_zip _ _ hvs).trans h

/-- Window-side conditions of a certificate whose edge list is `e₀ :: rest`. -/
def winCheck (d : SegData) (e0 : ℕ) (rest : List ℕ) : Bool :=
  decide (d.es = e0 :: rest) && decide ((e0 :: rest).getLast (List.cons_ne_nil _ _) = d.y) &&
  decide (19 * F * F ≤ e0 * d.L0) && decide (16011 * F * F ≤ d.y * d.L0 * 1000) && decide (e0 ≤ d.y) &&
  (consPairs d.es).all fun p => decide (p.1 + 2 * d.y ≤ F ∧ 2 * F * F ≤ (F - p.1 - 2 * d.y) * d.L0 * 100000)

lemma specTot_eq {L0 L1 hg : ℕ} : ∀ (specs : List WSpec), (∀ s ∈ specs, 0 < s.f ∧ 12 % s.f = 0) →
    specTot L0 L1 hg specs =
      (((specs.map fun s => (12 / s.f) * specVal L0 L1 hg s).sum : ℕ) : ℝ) / (12 * (F : ℝ) ^ 3)
  | [], _ => by simp [specTot]
  | s :: ss, h => by
    have ih := specTot_eq (L0 := L0) (L1 := L1) (hg := hg) ss fun s' hs' => h s' (by simp [hs'])
    unfold specTot at ih ⊢
    obtain ⟨hf0, hf12⟩ := h s (by simp)
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    have hF := F_pos
    have hfR : (0 : ℝ) < s.f := by exact_mod_cast hf0
    have hc : ((12 / s.f : ℕ) : ℝ) = 12 / (s.f : ℝ) := by
      rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero hf12) hfR.ne']; norm_num
    push_cast
    rw [hc]
    field_simp

lemma top_ok {y L0 : ℕ} (h : 3 * F * F ≤ (F - 3 * y) * L0 * 100000) (h3 : 3 * y ≤ F) {L : ℝ}
    (h0 : (L0 : ℝ) / F ≤ L) : 3 * edgeU y L + 1 ≤ bUof L := by
  have hF := F_pos
  have hL : 0 ≤ L := le_trans (by positivity) h0
  have e1 := edge_hi (e := y) hL
  have b1 := bU_lo (L := L)
  have h' : (3 * F * F : ℝ) ≤ ((F : ℝ) - 3 * y) * L0 * 100000 := by
    have : ((3 * F * F : ℕ) : ℝ) ≤ (((F - 3 * y) * L0 * 100000 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub h3] at this; linarith
  have hk : 3 / 100000 ≤ ((F : ℝ) - 3 * y) / F * L := by
    have hy : (0 : ℝ) ≤ (F : ℝ) - 3 * y := by
      have : ((3 * y : ℕ) : ℝ) ≤ F := by exact_mod_cast h3
      push_cast at this; linarith
    have : 3 / 100000 ≤ ((F : ℝ) - 3 * y) / F * ((L0 : ℝ) / F) := by
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]; nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left h0 (div_nonneg hy hF.le))
  have e : ((F : ℝ) - 3 * y) / F * L = L - 3 * ((y : ℝ) / F * L) := by field_simp
  have : (3 * edgeU y L + 1 : ℝ) < bUof L := by
    have h5 : 3 * ((edgeU y L : ℝ) / 100000) + 1 / 100000 < (bUof L : ℝ) / 100000 := by linarith
    have h6 : (3 * (edgeU y L : ℝ) + 1) / 100000 < (bUof L : ℝ) / 100000 := by
      rw [add_div, mul_div_assoc]; exact h5
    rwa [div_lt_div_iff_of_pos_right (by norm_num)] at h6
  exact_mod_cast this.le

theorem seg_mass_le (hGRH : CitedPremises.UpstreamGRHPremise) (hU : PSumUp) (hL : PSumLow)
    {d : SegData} (hside : segSide d = true) (hsum : SumOK d) {N : ℕ} (hN : 0 < N)
    (h0 : (d.L0 : ℝ) / F ≤ Real.log N) (h1 : Real.log N ≤ (d.L1 : ℝ) / F) :
    Real.log N * coarseWindowMass N (segWins d.y d.es (Real.log N)) ≤
      (d.MN : ℝ) / (F : ℝ) ^ 3 * ((N : ℝ) / 2) := by
  simp only [segSide, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hside
  obtain ⟨⟨⟨⟨⟨⟨hhg, hy2⟩, h3y⟩, htop⟩, hyL0⟩, hps⟩, hsp⟩ := hside
  unfold SumOK at hsum
  have hF := F_pos
  have hlog : 0 ≤ Real.log N := le_trans (by positivity) h0
  have hyL : 1 / 100000 ≤ (d.y : ℝ) / F * Real.log N := by
    have h' : (F * F : ℝ) ≤ d.y * d.L0 * 100000 := by exact_mod_cast hyL0
    have : 1 / 100000 ≤ (d.y : ℝ) / F * ((d.L0 : ℝ) / F) := by
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]; linarith
    exact this.trans (mul_le_mul_of_nonneg_left h0 (by positivity))
  have hrel := segRel hhg hlog hyL hps hy2 h3y (top_ok htop h3y h0)
  have hok : ∀ s ∈ segSpecs d.hg d.y d.es, SpecOK d.L0 d.L1 d.hg s := fun s hs => (hsp s hs).1
  have hmain := coarseWindowMass_le_spec hGRH hU hL hN _ hok h0 h1 _ hrel
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [specTot_eq _ fun s hs => ⟨(hsp s hs).1.2.2.2.2.2.1, (hsp s hs).2⟩]
  have hs' : (((segSpecs d.hg d.y d.es).map fun s => (12 / s.f) * specVal d.L0 d.L1 d.hg s).sum : ℝ) ≤
      12 * d.MN := by exact_mod_cast hsum
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hF3 : (0 : ℝ) < (F : ℝ) ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hs' hF3.le]

end ChenRay.Switched
