import ChenRay.Rosser.PackedSpec
import BuchstabSwitchingK2.FiniteSlabs.PackedGap.Step

/-!
# The packed gap step computes the slotwise step

For `Y = pk (tab y)` with slots below `2^b`, `numG` is `pk (tab numGS)` and `stepG` is
`pk (tab outG)` with `outG = ⌈IP · ⌈numGS / 2^s⌉ / 2^s⌉`, under the Boolean side
conditions `okG`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.PackedGap

open ChenRay.Pack ChenRay.Rosser.Packed Finset

/-- The row of `side`. -/
def ysel (side : ℕ) (yt yf : ℕ → ℕ) : ℕ → ℕ := if side = 0 then yt else yf

/-- The source row of coefficient `i` on `side`. -/
def srcS (side i : ℕ) (yt yf : ℕ → ℕ) : ℕ → ℕ :=
  if i % 2 = 0 then (if side = 0 then yf else yt) else (if side = 0 then yt else yf)

/-- Indicator of `indLo ≤ k < indHi`. -/
def indS (side i cost k : ℕ) : ℕ :=
  if indLo side i cost ≤ k then (if k < indHi i cost then 1 else 0) else 0

/-- The slotwise contribution of coefficient `i`. -/
def termS (s side cost : ℕ) (E : List ℕ) (yt yf : ℕ → ℕ) (i k : ℕ) : ℕ :=
  E.getD i 0 * (if minCapOrd side (i + 1) cost ≤ k then shiftF ((i + 1) * cost) (srcS side i yt yf) k else 0)
    + (if i % 2 = side then E.getD i 0 * 2 ^ s * indS side i cost k else 0)

/-- The slotwise numerator. -/
def numGS (s side cost : ℕ) (E : List ℕ) (yt yf : ℕ → ℕ) (k : ℕ) : ℕ :=
  ysel side yt yf k * 2 ^ s + ∑ i ∈ range E.length, termS s side cost E yt yf i k

/-- The slotwise output. -/
def outG (s side cost : ℕ) (bp : BinP) (yt yf : ℕ → ℕ) : ℕ → ℕ :=
  ceilF s (fun k => bp.IP * ceilF s (numGS s side cost bp.E yt yf) k)

lemma srcP_pk (W n side i : ℕ) (yt yf : ℕ → ℕ) :
    srcP side i (pk W (tab yt n)) (pk W (tab yf n)) = pk W (tab (srcS side i yt yf) n) := by
  unfold srcP srcS; split_ifs <;> rfl

lemma termP_eq (W n s side cost : ℕ) (hW : 1 ≤ W) (E : List ℕ) (yt yf : ℕ → ℕ)
    (ht : ∀ k < n, yt k < 2 ^ W) (hf : ∀ k < n, yf k < 2 ^ W) (i : ℕ) :
    termP W n s side cost E (pk W (tab yt n)) (pk W (tab yf n)) i =
      pk W (tab (termS s side cost E yt yf i) n) := by
  have hs : ∀ k < n, srcS side i yt yf k < 2 ^ W := by
    intro k hk; unfold srcS; split_ifs
    · exact hf k hk
    · exact ht k hk
    · exact ht k hk
    · exact hf k hk
  unfold termP
  rw [srcP_pk, maskGE_shiftT W n _ _ _ hs, pk_tab_smul]
  have hb : (if i % 2 = side then (E.getD i 0 * 2 ^ s) * ind W n (indLo side i cost) (indHi i cost) else 0) =
      pk W (tab (fun k => if i % 2 = side then E.getD i 0 * 2 ^ s * indS side i cost k else 0) n) := by
    split_ifs with h
    · rw [ind_eq W n _ _ hW, pk_tab_smul]; rfl
    · rw [pk_tab_zero]
  rw [hb, ← pk_tab_add]
  rfl

lemma fold_eq (W n : ℕ) (P : ℕ → ℕ) (t : ℕ → ℕ → ℕ) (hP : ∀ i, P i = pk W (tab (t i) n))
    (g : ℕ → ℕ) : ∀ m,
    (List.range m).foldl (fun acc i => acc + P i) (pk W (tab g n)) =
      pk W (tab (fun k => g k + ∑ i ∈ range m, t i k) n)
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, fold_eq W n P t hP g m]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hP, ← pk_tab_add]
    congr 1; apply tab_congr; intro k _
    rw [sum_range_succ]; ring

theorem numG_spec (W n s cost side : ℕ) (hW : 1 ≤ W) (E : List ℕ) (yt yf : ℕ → ℕ)
    (ht : ∀ k < n, yt k < 2 ^ W) (hf : ∀ k < n, yf k < 2 ^ W) :
    numG W n s cost E (pk W (tab yt n)) (pk W (tab yf n)) side =
      pk W (tab (numGS s side cost E yt yf) n) := by
  unfold numG
  have hinit : (if side = 0 then pk W (tab yt n) else pk W (tab yf n)) * 2 ^ s =
      pk W (tab (fun k => ysel side yt yf k * 2 ^ s) n) := by
    unfold ysel
    split_ifs <;> (rw [mul_comm, pk_tab_smul]; congr 1; apply tab_congr; intro k _; ring)
  rw [hinit, fold_eq W n _ _ (termP_eq W n s side cost hW E yt yf ht hf)]
  rfl

lemma ysel_lt {b side k : ℕ} {yt yf : ℕ → ℕ} (h : yt k < 2 ^ b ∧ yf k < 2 ^ b) :
    ysel side yt yf k < 2 ^ b := by
  unfold ysel; split_ifs
  · exact h.1
  · exact h.2

lemma srcS_lt {b side i k : ℕ} {yt yf : ℕ → ℕ} (h : yt k < 2 ^ b ∧ yf k < 2 ^ b) :
    srcS side i yt yf k < 2 ^ b := by
  unfold srcS; split_ifs
  · exact h.2
  · exact h.1
  · exact h.1
  · exact h.2

lemma termS_le (s b side cost : ℕ) (E : List ℕ) (yt yf : ℕ → ℕ) (i k : ℕ)
    (hy : ∀ k' ≤ k, yt k' < 2 ^ b ∧ yf k' < 2 ^ b) :
    termS s side cost E yt yf i k ≤ E.getD i 0 * 2 ^ b + E.getD i 0 * 2 ^ s := by
  unfold termS
  have h1 : (if minCapOrd side (i + 1) cost ≤ k then shiftF ((i + 1) * cost) (srcS side i yt yf) k else 0)
      ≤ 2 ^ b := by
    split_ifs
    · unfold shiftF; split_ifs
      · exact (srcS_lt (hy _ (Nat.sub_le _ _))).le
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  have h2 : (if i % 2 = side then E.getD i 0 * 2 ^ s * indS side i cost k else 0) ≤ E.getD i 0 * 2 ^ s := by
    split_ifs
    · have : indS side i cost k ≤ 1 := by unfold indS; split_ifs <;> omega
      calc E.getD i 0 * 2 ^ s * indS side i cost k ≤ E.getD i 0 * 2 ^ s * 1 := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    · exact Nat.zero_le _
  have := Nat.mul_le_mul_left (E.getD i 0) h1
  omega

lemma numGS_le (s b side cost : ℕ) (E : List ℕ) (yt yf : ℕ → ℕ) (k : ℕ)
    (hy : ∀ k' ≤ k, yt k' < 2 ^ b ∧ yf k' < 2 ^ b) :
    numGS s side cost E yt yf k ≤ 2 ^ b * 2 ^ s + E.sum * 2 ^ b + E.sum * 2 ^ s := by
  unfold numGS
  have h0 : ysel side yt yf k * 2 ^ s ≤ 2 ^ b * 2 ^ s :=
    Nat.mul_le_mul_right _ (ysel_lt (hy k le_rfl)).le
  have h1 : ∑ i ∈ range E.length, termS s side cost E yt yf i k ≤
      ∑ i ∈ range E.length, (E.getD i 0 * 2 ^ b + E.getD i 0 * 2 ^ s) :=
    sum_le_sum fun i _ => termS_le s b side cost E yt yf i k hy
  rw [sum_add_distrib, ← sum_mul, ← sum_mul] at h1
  have h2 := sum_getD_le E E.length
  have h3 := Nat.mul_le_mul_right (2 ^ b) h2
  have h4 := Nat.mul_le_mul_right (2 ^ s) h2
  omega

lemma okG_iff (W s b : ℕ) (bp : BinP) : okG W s b bp = true ↔
    2 ^ b * 2 ^ s + bp.E.sum * 2 ^ b + bp.E.sum * 2 ^ s + 2 ^ s ≤ 2 ^ W ∧
    bp.IP * ((2 ^ b * 2 ^ s + bp.E.sum * 2 ^ b + bp.E.sum * 2 ^ s) / 2 ^ s + 1) + 2 ^ s ≤ 2 ^ W := by
  simp [okG]

theorem stepG_spec (W n s b cost : ℕ) (hW : 1 ≤ W) (hsW : s ≤ W) (hbW : b ≤ W)
    (bp : BinP) (hok : okG W s b bp = true) (yt yf : ℕ → ℕ)
    (hy : ∀ k < n, yt k < 2 ^ b ∧ yf k < 2 ^ b) :
    stepG W n s cost bp (pk W (tab yt n), pk W (tab yf n)) =
      (pk W (tab (outG s 0 cost bp yt yf) n), pk W (tab (outG s 1 cost bp yt yf) n)) ∧
    ∀ side, ∀ k < n, outG s side cost bp yt yf k < 2 ^ W := by
  rw [okG_iff] at hok
  obtain ⟨hB1, hB2⟩ := hok
  have hbw : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hbW
  have ht : ∀ k < n, yt k < 2 ^ W := fun k hk => lt_of_lt_of_le (hy k hk).1 hbw
  have hf : ∀ k < n, yf k < 2 ^ W := fun k hk => lt_of_lt_of_le (hy k hk).2 hbw
  have hsp := Nat.two_pow_pos s
  set M := 2 ^ b * 2 ^ s + bp.E.sum * 2 ^ b + bp.E.sum * 2 ^ s
  have hnb : ∀ side, ∀ k < n, numGS s side cost bp.E yt yf k ≤ M := fun side k hk =>
    numGS_le s b side cost bp.E yt yf k (fun k' hk' => hy k' (by omega))
  have hc1 : ∀ side, ∀ k < n, numGS s side cost bp.E yt yf k + (2 ^ s - 1) < 2 ^ W := by
    intro side k hk; have := hnb side k hk; omega
  have hc2 : ∀ side, ∀ k < n, bp.IP * ceilF s (numGS s side cost bp.E yt yf) k + (2 ^ s - 1) < 2 ^ W := by
    intro side k hk
    have := Nat.mul_le_mul_left bp.IP (ceilF_le s M _ k (hnb side k hk))
    omega
  have hout : ∀ side, ceilSlots W n s (bp.IP * ceilSlots W n s
      (numG W n s cost bp.E (pk W (tab yt n)) (pk W (tab yf n)) side)) =
        pk W (tab (outG s side cost bp yt yf) n) := by
    intro side
    rw [numG_spec W n s cost side hW bp.E yt yf ht hf, ceilSlots_eq W n s hW hsW _ (hc1 side),
      pk_tab_smul, ceilSlots_eq W n s hW hsW _ (hc2 side)]
    rfl
  refine ⟨?_, ?_⟩
  · unfold stepG; rw [hout, hout]
  · intro side k hk
    unfold outG ceilF
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (hc2 side k hk)

end BuchstabSwitchingK2.FiniteSlabs.PackedGap
