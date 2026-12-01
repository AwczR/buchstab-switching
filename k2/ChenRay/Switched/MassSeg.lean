import ChenRay.Switched.MassBound
import ChenRay.Switched.WinCover

/-!
# Scale-covariant windows and their specifications

For `L = log N`, the windows are `famWindows` with all edges at `⌈γ · L · 10⁵⌉` for fixed slopes
`γ = e/F` (`edgeU e L`) and `bU = ⌈L · 10⁵⌉ + 1`. The `q`-pieces are consecutive pairs of the
list `es` (`e₀ = z`, …, last `= y`).

`segRel`: they match the natural-number specifications `segSpecs hg y es` (`WinRel`) at every `L`
with `(y/F) L ≥ 1`, under checkable conditions on `es`, `y` (`PairOK`, `TopOK`).
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs Finset Fx
open scoped Classical

/-- The window edge of slope `e/F` at `L`. -/
noncomputable def edgeU (e : ℕ) (L : ℝ) : ℕ := ⌈(e : ℝ) / F * L * 100000⌉₊
noncomputable def bUof (L : ℝ) : ℕ := ⌈L * 100000⌉₊ + 1

def consPairs : List ℕ → List (ℕ × ℕ)
  | a :: b :: t => (a, b) :: consPairs (b :: t)
  | _ => []

lemma consPairs_eq_zip : ∀ (z : ℕ) (t : List ℕ), consPairs (z :: t) = (z :: t).zip t
  | z, [] => rfl
  | z, b :: t => by rw [consPairs, consPairs_eq_zip b t, List.zip_cons_cons]

lemma consPairs_map (f : ℕ → ℕ) : ∀ es : List ℕ, consPairs (es.map f) = (consPairs es).map fun p => (f p.1, f p.2)
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    simp only [List.map_cons, consPairs]
    rw [← List.map_cons, consPairs_map f (b :: t)]

noncomputable def segPairs (es : List ℕ) (L : ℝ) : List (ℕ × ℕ) := consPairs (es.map fun e => edgeU e L)

noncomputable def segWins (y : ℕ) (es : List ℕ) (L : ℝ) : List CoarseWindowU :=
  famWindows (segPairs es L) (edgeU y L) (bUof L)

/-- `⌈a / b⌉`. -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

lemma cdiv_mul_ge (a b : ℕ) (hb : 0 < b) : a ≤ cdiv a b * b := by
  unfold cdiv
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  rw [mul_comm] at h1
  generalize (a + b - 1) / b * b = P at *
  omega

lemma div_le_cdiv {a c b : ℕ} (hb : 0 < b) (h : a ≤ c) : a / b ≤ cdiv c b := by
  unfold cdiv
  exact Nat.div_le_div_right (by omega)

/-- `F1` and `F2` specifications of the piece `(l, r]`. -/
def specA (hg y l r : ℕ) : WSpec :=
  ⟨4, l / hg, cdiv r hg - l / hg, y / hg, cdiv ((F - l) / 2) hg - y / hg, y, (F - l) / 2⟩
def specB (hg y l r : ℕ) : WSpec :=
  ⟨2, l / hg, cdiv r hg - l / hg, y / hg, cdiv ((F - l) / 2) hg - y / hg, (F - l) / 2, F - l - y⟩
/-- `D` and `D'`. -/
def specC (hg y : ℕ) : WSpec :=
  ⟨6, y / hg, cdiv ((F - y) / 2) hg - y / hg, y / hg, cdiv ((F - y) / 2) hg - y / hg, y, (F - y) / 2⟩
def specD (hg y : ℕ) : WSpec :=
  ⟨2, y / hg, cdiv ((F - y) / 2) hg - y / hg, y / hg, cdiv ((F - y) / 2) hg - y / hg,
    (F - y) / 2, F - y - y⟩

def segSpecs (hg y : ℕ) (es : List ℕ) : List WSpec :=
  (consPairs es).flatMap (fun p => [specA hg y p.1 p.2, specB hg y p.1 p.2]) ++ [specC hg y, specD hg y]

/-! ### Real bounds on the edges -/

lemma F_even : F % 2 = 0 := by unfold F; decide

lemma edge_lo {e : ℕ} {L : ℝ} : (e : ℝ) / F * L ≤ (edgeU e L : ℝ) / 100000 := by
  unfold edgeU
  rw [le_div_iff₀ (by norm_num)]; exact Nat.le_ceil _

lemma edge_hi {e : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    (edgeU e L : ℝ) / 100000 < (e : ℝ) / F * L + 1 / 100000 := by
  have hF := F_pos
  unfold edgeU
  have := Nat.ceil_lt_add_one (show 0 ≤ (e : ℝ) / F * L * 100000 by positivity)
  rw [div_lt_iff₀ (by norm_num)]; linarith

lemma bU_lo {L : ℝ} : L + 1 / 100000 ≤ (bUof L : ℝ) / 100000 := by
  unfold bUof; push_cast
  have := Nat.le_ceil (L * 100000)
  rw [le_div_iff₀ (by norm_num)]; linarith

lemma bU_hi {L : ℝ} (hL : 0 ≤ L) : (bUof L : ℝ) / 100000 < L + 2 / 100000 := by
  unfold bUof; push_cast
  have := Nat.ceil_lt_add_one (show 0 ≤ L * 100000 by positivity)
  rw [div_lt_iff₀ (by norm_num)]; linarith

lemma half_cast (x : ℕ) : (x : ℝ) / 2 - 1 / 2 ≤ ((x / 2 : ℕ) : ℝ) ∧ ((x / 2 : ℕ) : ℝ) ≤ (x : ℝ) / 2 := by
  have h1 : x ≤ 2 * (x / 2) + 1 := by omega
  have h2 : 2 * (x / 2) ≤ x := by omega
  have h1' : (x : ℝ) ≤ 2 * ((x / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
  have h2' : 2 * ((x / 2 : ℕ) : ℝ) ≤ x := by exact_mod_cast h2
  constructor <;> linarith

lemma half_exact {l : ℕ} (hl : l ≤ F) (h2 : l % 2 = 0) : (((F - l) / 2 : ℕ) : ℝ) = ((F : ℝ) - l) / 2 := by
  have := F_even
  have e : 2 * ((F - l) / 2) = F - l := by omega
  have e' : (2 : ℝ) * (((F - l) / 2 : ℕ) : ℝ) = ((F - l : ℕ) : ℝ) := by exact_mod_cast e
  rw [Nat.cast_sub hl] at e'; linarith

lemma lattice_lo {i hg : ℕ} (e : ℕ) (hi : i * hg ≤ e) {L : ℝ} (hL : 0 ≤ L) {U : ℕ}
    (hU : (e : ℝ) / F * L ≤ (U : ℝ) / 100000) : (i : ℝ) * ((hg : ℝ) / F) * L ≤ (U : ℝ) / 100000 := by
  have hF := F_pos
  have : (i : ℝ) * hg ≤ e := by exact_mod_cast hi
  have : (i : ℝ) * ((hg : ℝ) / F) ≤ (e : ℝ) / F := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right this hF.le
  nlinarith

lemma lattice_hi {c hg : ℕ} (e : ℝ) (hc : e ≤ c * hg) {L : ℝ} (hL : 0 ≤ L) {U : ℝ}
    (hU : U ≤ e / F * L + 2 / 100000) : U ≤ (c : ℝ) * ((hg : ℝ) / F) * L + 2 / 100000 := by
  have hF := F_pos
  have : e / F ≤ (c : ℝ) * ((hg : ℝ) / F) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hc hF.le
  nlinarith

/-- The `C`-edge `(bU - lU)/2` in real terms. -/
lemma halfEdge {L : ℝ} (hL : 0 ≤ L) {l lU bU : ℕ} (hlF : l ≤ F) (hl2 : l % 2 = 0)
    (hlU1 : (l : ℝ) / F * L ≤ (lU : ℝ) / 100000) (hlU2 : (lU : ℝ) / 100000 < (l : ℝ) / F * L + 1 / 100000)
    (hb1 : L + 1 / 100000 ≤ (bU : ℝ) / 100000) (hb2 : (bU : ℝ) / 100000 < L + 2 / 100000) :
    (((F - l) / 2 : ℕ) : ℝ) / F * L - 1 / 200000 ≤ (((bU - lU) / 2 : ℕ) : ℝ) / 100000 ∧
      (((bU - lU) / 2 : ℕ) : ℝ) / 100000 ≤ (((F - l) / 2 : ℕ) : ℝ) / F * L + 1 / 100000 := by
  have hF := F_pos
  have hlL : (l : ℝ) / F * L ≤ L := by
    have : (l : ℝ) / F ≤ 1 := by rw [div_le_one hF]; exact_mod_cast hlF
    nlinarith
  have hlb : lU ≤ bU := by
    have : (lU : ℝ) < bU := by
      have := lt_of_lt_of_le hlU2 (by linarith : (l : ℝ) / F * L + 1 / 100000 ≤ (bU : ℝ) / 100000)
      rwa [div_lt_div_iff_of_pos_right (by norm_num)] at this
    exact_mod_cast this.le
  have hh := half_cast (bU - lU)
  rw [Nat.cast_sub hlb] at hh
  rw [half_exact hlF hl2]
  have e : ((F : ℝ) - l) / 2 / F * L = (L - (l : ℝ) / F * L) / 2 := by field_simp
  rw [e]
  constructor
  · have : ((bU : ℝ) - lU) / 2 - 1 / 2 ≤ (((bU - lU) / 2 : ℕ) : ℝ) := hh.1
    have h2 : (((bU : ℝ) - lU) / 2 - 1 / 2) / 100000 ≤ (((bU - lU) / 2 : ℕ) : ℝ) / 100000 :=
      div_le_div_of_nonneg_right this (by norm_num)
    have e2 : (((bU : ℝ) - lU) / 2 - 1 / 2) / 100000 = ((bU : ℝ) / 100000 - (lU : ℝ) / 100000) / 2 - 1 / 200000 := by ring
    linarith
  · have h2 : (((bU - lU) / 2 : ℕ) : ℝ) / 100000 ≤ (((bU : ℝ) - lU) / 2) / 100000 :=
      div_le_div_of_nonneg_right hh.2 (by norm_num)
    have e2 : (((bU : ℝ) - lU) / 2) / 100000 = ((bU : ℝ) / 100000 - (lU : ℝ) / 100000) / 2 := by ring
    linarith

lemma rcells {hg : ℕ} (hhg : 0 < hg) {L : ℝ} (hL : 0 ≤ L) {y c : ℕ} (hyc : y ≤ c) {yU R : ℕ}
    (hyU : (y : ℝ) / F * L ≤ (yU : ℝ) / 100000)
    (hR : (R : ℝ) / 100000 ≤ (c : ℝ) / F * L + 1 / 100000) :
    ((y / hg : ℕ) : ℝ) * ((hg : ℝ) / F) * L ≤ (yU : ℝ) / 100000 ∧
      (R : ℝ) / 100000 ≤ (((y / hg : ℕ) : ℝ) + ((cdiv c hg - y / hg : ℕ) : ℝ)) * ((hg : ℝ) / F) * L +
        2 / 100000 := by
  refine ⟨lattice_lo y (Nat.div_mul_le_self y hg) hL hyU, ?_⟩
  rw [← Nat.cast_add, Nat.add_sub_cancel' (div_le_cdiv hhg hyc)]
  refine lattice_hi (c : ℝ) (by exact_mod_cast cdiv_mul_ge c hg hhg) hL (by linarith)

theorem rel_A {hg : ℕ} (hhg : 0 < hg) {L : ℝ} (hL : 0 ≤ L) {f l y iq0 nq lU rU yU bU : ℕ}
    (hlF : l ≤ F) (hl2 : l % 2 = 0) (hly : 2 * y + l ≤ F)
    (hlU1 : (l : ℝ) / F * L ≤ (lU : ℝ) / 100000) (hlU2 : (lU : ℝ) / 100000 < (l : ℝ) / F * L + 1 / 100000)
    (hyU1 : (y : ℝ) / F * L ≤ (yU : ℝ) / 100000) (hyU2 : (yU : ℝ) / 100000 < (y : ℝ) / F * L + 1 / 100000)
    (hb1 : L + 1 / 100000 ≤ (bU : ℝ) / 100000) (hb2 : (bU : ℝ) / 100000 < L + 2 / 100000)
    (hq1 : (iq0 : ℝ) * ((hg : ℝ) / F) * L ≤ (lU : ℝ) / 100000)
    (hq2 : (rU : ℝ) / 100000 ≤ ((iq0 : ℝ) + nq) * ((hg : ℝ) / F) * L + 2 / 100000) :
    WinRel hg L ⟨f, iq0, nq, y / hg, cdiv ((F - l) / 2) hg - y / hg, y, (F - l) / 2⟩
      ⟨f, lU, rU, yU, (bU - lU) / 2, yU, (bU - lU) / 2⟩ := by
  have hap := apN_ge; have hbp := bpN_le; have hah := ahN_le; have hbh := bhN_ge
  have hH := halfEdge hL hlF hl2 hlU1 hlU2 hb1 hb2
  have hr := rcells hhg hL (c := (F - l) / 2) (by omega) hyU1 hH.2
  simp only [WinRel, wTp, wTh]
  refine ⟨trivial, hq1, hq2, hr.1, hr.2, by linarith, by linarith, by linarith, by linarith⟩

theorem rel_B {hg : ℕ} (hhg : 0 < hg) {L : ℝ} (hL : 0 ≤ L) {f l y iq0 nq lU rU yU bU : ℕ}
    (hlF : l ≤ F) (hl2 : l % 2 = 0) (hly : 2 * y + l ≤ F)
    (hlU1 : (l : ℝ) / F * L ≤ (lU : ℝ) / 100000) (hlU2 : (lU : ℝ) / 100000 < (l : ℝ) / F * L + 1 / 100000)
    (hyU1 : (y : ℝ) / F * L ≤ (yU : ℝ) / 100000) (hyU2 : (yU : ℝ) / 100000 < (y : ℝ) / F * L + 1 / 100000)
    (hb1 : L + 1 / 100000 ≤ (bU : ℝ) / 100000) (hb2 : (bU : ℝ) / 100000 < L + 2 / 100000)
    (hyL : 1 / 100000 ≤ (y : ℝ) / F * L)
    (hq1 : (iq0 : ℝ) * ((hg : ℝ) / F) * L ≤ (lU : ℝ) / 100000)
    (hq2 : (rU : ℝ) / 100000 ≤ ((iq0 : ℝ) + nq) * ((hg : ℝ) / F) * L + 2 / 100000) :
    WinRel hg L ⟨f, iq0, nq, y / hg, cdiv ((F - l) / 2) hg - y / hg, (F - l) / 2, F - l - y⟩
      ⟨f, lU, rU, yU, (bU - lU) / 2, (bU - lU) / 2, bU - lU - yU⟩ := by
  have hF := F_pos
  have hap := apN_ge; have hbp := bpN_le; have hah := ahN_le; have hbh := bhN_ge
  have hH := halfEdge hL hlF hl2 hlU1 hlU2 hb1 hb2
  have hr := rcells hhg hL (c := (F - l) / 2) (by omega) hyU1 hH.2
  -- `bU - lU - yU`
  have hsl : (((F - l - y : ℕ) : ℝ)) / F * L = L - (l : ℝ) / F * L - (y : ℝ) / F * L := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; field_simp
  have hyy : (y : ℝ) / F * L ≤ ((F - l - y : ℕ) : ℝ) / F * L := by
    have : (y : ℝ) ≤ ((F - l - y : ℕ) : ℝ) := by exact_mod_cast (by omega : y ≤ F - l - y)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right this hF.le) hL
  have hlyb : lU + yU ≤ bU := by
    have : (lU : ℝ) + yU < bU := by
      have h3 : (lU : ℝ) / 100000 + (yU : ℝ) / 100000 < (bU : ℝ) / 100000 := by linarith
      have h4 : ((lU : ℝ) + yU) / 100000 < (bU : ℝ) / 100000 := by rw [add_div]; exact h3
      rwa [div_lt_div_iff_of_pos_right (by norm_num)] at h4
    exact_mod_cast this.le
  have hc : ((bU - lU - yU : ℕ) : ℝ) / 100000 = (bU : ℝ) / 100000 - (lU : ℝ) / 100000 - (yU : ℝ) / 100000 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
  simp only [WinRel, wTp, wTh]
  refine ⟨trivial, hq1, hq2, hr.1, hr.2, by linarith [hH.1], by linarith [hH.2], ?_, ?_⟩
  · rw [hc]; linarith
  · rw [hc]; linarith

lemma qcells {hg : ℕ} (hhg : 0 < hg) {L : ℝ} (hL : 0 ≤ L) {l r : ℕ} (hlr : l ≤ r) :
    ((l / hg : ℕ) : ℝ) * ((hg : ℝ) / F) * L ≤ (edgeU l L : ℝ) / 100000 ∧
      (edgeU r L : ℝ) / 100000 ≤ (((l / hg : ℕ) : ℝ) + ((cdiv r hg - l / hg : ℕ) : ℝ)) * ((hg : ℝ) / F) * L +
        2 / 100000 := by
  refine ⟨lattice_lo l (Nat.div_mul_le_self l hg) hL edge_lo, ?_⟩
  rw [← Nat.cast_add, Nat.add_sub_cancel' (div_le_cdiv hhg hlr)]
  refine lattice_hi (r : ℝ) (by exact_mod_cast cdiv_mul_ge r hg hhg) hL ?_
  have := edge_hi (e := r) hL; linarith

lemma forall2_append {α β : Type*} {R : α → β → Prop} {l1 l3 : List α} {l2 l4 : List β}
    (h1 : List.Forall₂ R l1 l2) (h2 : List.Forall₂ R l3 l4) : List.Forall₂ R (l1 ++ l3) (l2 ++ l4) := by
  induction h1 with
  | nil => simpa using h2
  | cons h _ ih => exact List.Forall₂.cons h ih

/-- Checkable conditions on a piece `(l, r]`. -/
def PairOK (y : ℕ) (p : ℕ × ℕ) : Prop := p.1 ≤ p.2 ∧ p.1 % 2 = 0 ∧ 2 * y + p.1 ≤ F

instance (y : ℕ) (p : ℕ × ℕ) : Decidable (PairOK y p) := by unfold PairOK; infer_instance

lemma forall2_med {hg y : ℕ} (hhg : 0 < hg) {L : ℝ} (hL : 0 ≤ L) (hyL : 1 / 100000 ≤ (y : ℝ) / F * L) :
    ∀ ps : List (ℕ × ℕ), (∀ p ∈ ps, PairOK y p) →
    List.Forall₂ (WinRel hg L) (ps.flatMap fun p => [specA hg y p.1 p.2, specB hg y p.1 p.2])
      ((ps.map fun p => (edgeU p.1 L, edgeU p.2 L)).flatMap fun (lU, rU) =>
        [(⟨4, lU, rU, edgeU y L, (bUof L - lU) / 2, edgeU y L, (bUof L - lU) / 2⟩ : CoarseWindowU),
         ⟨2, lU, rU, edgeU y L, (bUof L - lU) / 2, (bUof L - lU) / 2, bUof L - lU - edgeU y L⟩])
  | [], _ => by simp
  | p :: ps, h => by
    obtain ⟨hlr, hl2, hly⟩ := h p (by simp)
    have hq := qcells hhg hL hlr
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (forall2_med hhg hL hyL ps fun p' hp' => h p' (by simp [hp'])))
    · exact rel_A hhg hL (by omega) hl2 hly edge_lo (edge_hi hL) edge_lo (edge_hi hL) bU_lo (bU_hi hL) hq.1 hq.2
    · exact rel_B hhg hL (by omega) hl2 hly edge_lo (edge_hi hL) edge_lo (edge_hi hL) bU_lo (bU_hi hL) hyL
        hq.1 hq.2

theorem segRel {hg y : ℕ} (hhg : 0 < hg) {L : ℝ} (hL : 0 ≤ L) (hyL : 1 / 100000 ≤ (y : ℝ) / F * L)
    {es : List ℕ} (hps : ∀ p ∈ consPairs es, PairOK y p) (hy2 : y % 2 = 0) (h3y : 3 * y ≤ F)
    (htop : 3 * edgeU y L + 1 ≤ bUof L) :
    List.Forall₂ (WinRel hg L) (segSpecs hg y es) (segWins y es L) := by
  unfold segWins famWindows segPairs segSpecs
  rw [ite_eq_left htop, consPairs_map]
  refine forall2_append (forall2_med hhg hL hyL _ hps) ?_
  have hH := halfEdge hL (l := y) (lU := edgeU y L) (by omega) hy2 edge_lo (edge_hi hL) bU_lo (bU_hi hL)
  have hr := rcells hhg hL (y := y) (c := (F - y) / 2) (by omega) edge_lo hH.2
  have e2 : bUof L - 2 * edgeU y L = bUof L - edgeU y L - edgeU y L := by omega
  rw [e2]
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
  · exact rel_A hhg hL (by omega) hy2 (by omega) edge_lo (edge_hi hL) edge_lo (edge_hi hL) bU_lo (bU_hi hL)
      hr.1 hr.2
  · exact rel_B hhg hL (by omega) hy2 (by omega) edge_lo (edge_hi hL) edge_lo (edge_hi hL) bU_lo (bU_hi hL)
      hyL hr.1 hr.2

end ChenRay.Switched
