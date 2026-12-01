import ChenRay.Switched.SegmentN

/-!
# The windows of a segment over a piece, in boxes

For `log N = L ∈ [a', b']` every `U`-field of `segWins y es L` moves in an integer interval: the edges
`edgeU e L` lie in `[lo, hi]` once `lo - 1 < e a'/F·10⁵` and `e b'/F·10⁵ ≤ hi` (`edgeU_mem`), and
`famWindows` is monotone in its inputs. `famBoxes` builds the boxes, `segWins_boxes` matches windows to
boxes (`List.Forall₂ InBox`), and `sum_le_boxes` bounds a window sum by a box sum.
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs Fx

/-- `x ∈ [I.1, I.2]`. -/
def inI (x : ℕ) (I : ℕ × ℕ) : Prop := I.1 ≤ x ∧ x ≤ I.2

/-- A box of windows: the factor denominator and an interval for each `U`-field. -/
structure WBox where
  fd : ℕ
  qL : ℕ × ℕ
  qH : ℕ × ℕ
  rL : ℕ × ℕ
  rH : ℕ × ℕ
  sL : ℕ × ℕ
  sH : ℕ × ℕ
  deriving DecidableEq, Repr

def InBox (w : CoarseWindowU) (B : WBox) : Prop :=
  w.facDen = B.fd ∧ inI w.qLoU B.qL ∧ inI w.qHiU B.qH ∧ inI w.rLoU B.rL ∧ inI w.rHiU B.rH ∧
    inI w.sLoU B.sL ∧ inI w.sHiU B.sH

/-- The interval of `(b - l)/2`. -/
def halfI (b l : ℕ × ℕ) : ℕ × ℕ := ((b.1 - l.2) / 2, (b.2 - l.1) / 2)

/-- The boxes of `famWindows` (in the case `3 yU + 1 ≤ bU`). -/
def famBoxes (pairs : List ((ℕ × ℕ) × (ℕ × ℕ))) (yI bI : ℕ × ℕ) : List WBox :=
  pairs.flatMap (fun pr => [⟨4, pr.1, pr.2, yI, halfI bI pr.1, yI, halfI bI pr.1⟩,
      ⟨2, pr.1, pr.2, yI, halfI bI pr.1, halfI bI pr.1, (bI.1 - pr.1.2 - yI.2, bI.2 - pr.1.1 - yI.1)⟩]) ++
    [⟨6, yI, halfI bI yI, yI, halfI bI yI, yI, halfI bI yI⟩,
     ⟨2, yI, halfI bI yI, yI, halfI bI yI, halfI bI yI, (bI.1 - 2 * yI.2, bI.2 - 2 * yI.1)⟩]

/-- Consecutive pairs of a list of intervals. -/
def consP : List (ℕ × ℕ) → List ((ℕ × ℕ) × (ℕ × ℕ))
  | a :: b :: t => (a, b) :: consP (b :: t)
  | _ => []

lemma forall₂_append {α β : Type*} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β} {l3 : List α} {l4 : List β},
      List.Forall₂ R l1 l2 → List.Forall₂ R l3 l4 → List.Forall₂ R (l1 ++ l3) (l2 ++ l4)
  | [], [], _, _, _, h => by simpa using h
  | _ :: _, _ :: _, _, _, List.Forall₂.cons h1 h2, h => List.Forall₂.cons h1 (forall₂_append h2 h)

lemma consPairs_boxes : ∀ {xs : List ℕ} {Is : List (ℕ × ℕ)}, List.Forall₂ (fun x I => inI x I) xs Is →
    List.Forall₂ (fun p I => inI p.1 I.1 ∧ inI p.2 I.2) (consPairs xs) (consP Is)
  | [], [], _ => by simp [consPairs, consP]
  | [_], [_], _ => by simp [consPairs, consP]
  | a :: b :: t, I :: J :: T, List.Forall₂.cons h1 (List.Forall₂.cons h2 h3) => by
    simp only [consPairs, consP]
    exact List.Forall₂.cons ⟨h1, h2⟩ (consPairs_boxes (List.Forall₂.cons h2 h3))

theorem famWindows_boxes {pairs : List (ℕ × ℕ)} {pI : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hp : List.Forall₂ (fun p I => inI p.1 I.1 ∧ inI p.2 I.2) pairs pI) {yU bU : ℕ} {yI bI : ℕ × ℕ}
    (hy : inI yU yI) (hb : inI bU bI) (h3 : 3 * yI.2 + 1 ≤ bI.1) :
    List.Forall₂ InBox (famWindows pairs yU bU) (famBoxes pI yI bI) := by
  unfold inI at hy hb
  unfold famWindows famBoxes
  simp only [show 3 * yU + 1 ≤ bU by omega, ↓reduceIte]
  refine forall₂_append ?_ ?_
  · induction hp with
    | nil => simp
    | @cons p I ps Is h _ ih =>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      simp only [List.flatMap_cons]
      refine forall₂_append ?_ ih
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil) <;>
        simp only [InBox, inI, halfI, true_and] <;> omega
  · refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil) <;>
      simp only [InBox, inI, halfI, true_and] <;> omega

/-- The edge `edgeU e L` over `L ∈ [a', b']`. -/
theorem edgeU_mem {e lo hi : ℕ} {aq bq : ℚ} (hlo : 1 ≤ lo)
    (h1 : ((lo - 1 : ℕ) : ℚ) < (e : ℚ) / F * aq * 100000) (h2 : (e : ℚ) / F * bq * 100000 ≤ hi)
    {L : ℝ} (hL1 : (aq : ℝ) ≤ L) (hL2 : L ≤ bq) : inI (edgeU e L) (lo, hi) := by
  have hc : (0 : ℝ) ≤ (e : ℝ) / F := by positivity
  have h1' : (((lo - 1 : ℕ) : ℚ) : ℝ) < (((e : ℚ) / F * aq * 100000 : ℚ) : ℝ) := by exact_mod_cast h1
  have h2' : (((e : ℚ) / F * bq * 100000 : ℚ) : ℝ) ≤ ((hi : ℚ) : ℝ) := by exact_mod_cast h2
  push_cast at h1' h2'
  unfold edgeU inI
  constructor
  · have : lo - 1 < ⌈(e : ℝ) / F * L * 100000⌉₊ := by
      rw [Nat.lt_ceil]
      have := mul_le_mul_of_nonneg_left hL1 hc
      nlinarith
    omega
  · rw [Nat.ceil_le]
    have := mul_le_mul_of_nonneg_left hL2 hc
    nlinarith

/-- `bUof L` over `L ∈ [a', b']`. -/
theorem bUof_mem {lo hi : ℕ} {aq bq : ℚ} (hlo : 2 ≤ lo) (hhi : 1 ≤ hi) (h1 : ((lo - 2 : ℕ) : ℚ) < aq * 100000)
    (h2 : bq * 100000 + 1 ≤ hi) {L : ℝ} (hL1 : (aq : ℝ) ≤ L) (hL2 : L ≤ bq) : inI (bUof L) (lo, hi) := by
  have h1' : (((lo - 2 : ℕ) : ℚ) : ℝ) < ((aq * 100000 : ℚ) : ℝ) := by exact_mod_cast h1
  have h2' : ((bq * 100000 + 1 : ℚ) : ℝ) ≤ ((hi : ℚ) : ℝ) := by exact_mod_cast h2
  push_cast at h1' h2'
  unfold bUof inI
  constructor
  · have : lo - 2 < ⌈L * 100000⌉₊ := by
      rw [Nat.lt_ceil]; nlinarith
    omega
  · have : ⌈L * 100000⌉₊ ≤ hi - 1 := by
      rw [Nat.ceil_le, Nat.cast_sub hhi]; push_cast; nlinarith
    omega

/-- A window sum is bounded by a box sum. -/
theorem sum_le_boxes {f : CoarseWindowU → ℝ} {g : WBox → ℝ} (h : ∀ w B, InBox w B → f w ≤ g B) :
    ∀ {ws : List CoarseWindowU} {Bs : List WBox}, List.Forall₂ InBox ws Bs →
      (ws.map f).sum ≤ (Bs.map g).sum
  | [], [], _ => by simp
  | _ :: _, _ :: _, List.Forall₂.cons h1 h2 => by
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h _ _ h1) (sum_le_boxes h h2)

/-- **The windows of a segment over a piece lie in the boxes.** -/
theorem segWins_boxes {y : ℕ} {es : List ℕ} {L : ℝ} {eI : List (ℕ × ℕ)} {yI bI : ℕ × ℕ}
    (he : List.Forall₂ (fun e I => inI (edgeU e L) I) es eI) (hy : inI (edgeU y L) yI)
    (hb : inI (bUof L) bI) (h3 : 3 * yI.2 + 1 ≤ bI.1) :
    List.Forall₂ InBox (segWins y es L) (famBoxes (consP eI) yI bI) := by
  unfold segWins segPairs
  refine famWindows_boxes (consPairs_boxes ?_) hy hb h3
  clear hy hb h3
  induction he with
  | nil => exact List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih

end ChenRay.Switched
