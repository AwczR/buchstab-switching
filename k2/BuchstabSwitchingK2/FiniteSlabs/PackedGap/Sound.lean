import ChenRay.Rosser.PackedSound
import BuchstabSwitchingK2.FiniteSlabs.PackedGap.Spec
import BuchstabSwitchingK2.FiniteSlabs.GapRows

/-!
# Soundness of the packed gap DP

A packed state dominates the Rosser gap function of bins `1 .. z` (`Dom`); one valid bin step
preserves it (`step_dom`), so does a checked run (`runG_dom`), and decoding gives rows with
`GapRowsOK` (`gapRowsOK_rowsOf`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.PackedGap

open ChenRay.Pack ChenRay.Rosser.Packed Finset

/-- The sieve density `g(p) = 1/(p-1)`. -/
noncomputable abbrev gR : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)

lemma sum_Icc_one_eq_range (F : ℕ → ℝ) : ∀ m, ∑ r ∈ Icc 1 m, F r = ∑ i ∈ range m, F (i + 1)
  | 0 => by simp
  | m + 1 => by rw [Finset.sum_Icc_succ_top (by omega), sum_range_succ, sum_Icc_one_eq_range F m]

lemma sum_range_le_of_tail (F G : ℕ → ℝ) (m L : ℕ) (hG : ∀ i, 0 ≤ G i)
    (h1 : ∀ i < m, i < L → F i ≤ G i) (h2 : ∀ i < m, L ≤ i → F i ≤ 0) :
    ∑ i ∈ range m, F i ≤ ∑ i ∈ range L, G i := by
  calc ∑ i ∈ range m, F i ≤ ∑ i ∈ range m, (if i < L then G i else 0) :=
        sum_le_sum fun i hi => by
          have hi' := mem_range.mp hi
          split_ifs with h
          · exact h1 i hi' h
          · exact h2 i hi' (not_lt.mp h)
    _ = ∑ i ∈ (range m).filter (· < L), G i := (sum_filter _ _).symm
    _ ≤ ∑ i ∈ range L, G i := sum_le_sum_of_subset_of_nonneg
          (fun i hi => mem_range.mpr (mem_filter.mp hi).2) (fun i _ _ => hG i)

/-- One side of `blockGapNum`, uniformly in `side`. -/
noncomputable def bSide (g : ℕ → ℝ) (cost rMax : ℕ) (S : Finset ℕ) (tp tm : ℕ → ℝ) (side k : ℕ) : ℝ :=
  (if side = 0 then tp else tm) k + ∑ r ∈ Icc 1 rMax, elemSymm g S r *
    ((if minCapOrd side r cost ≤ k then
        (if r % 2 = 1 then (if side = 0 then tm else tp) else (if side = 0 then tp else tm)) (k - r * cost)
      else 0) +
     (if (r - 1) % 2 = side ∧ (if r = 1 then 0 else minCapOrd side (r - 1) cost) ≤ k ∧
        k < (r + 2) * cost + 1 then 1 else 0))

lemma blockGapNum_fst (g : ℕ → ℝ) (cost rMax : ℕ) (S : Finset ℕ) (tp tm : ℕ → ℝ) (k : ℕ) :
    (blockGapNum g cost rMax S tp tm).1 k = bSide g cost rMax S tp tm 0 k := by
  simp [blockGapNum, bSide]

lemma blockGapNum_snd (g : ℕ → ℝ) (cost rMax : ℕ) (S : Finset ℕ) (tp tm : ℕ → ℝ) (k : ℕ) :
    (blockGapNum g cost rMax S tp tm).2 k = bSide g cost rMax S tp tm 1 k := by
  simp [blockGapNum, bSide]

lemma mul_le_minCapOrd (side r cost : ℕ) (hr : 1 ≤ r) : r * cost ≤ minCapOrd side r cost := by
  unfold minCapOrd
  split_ifs with h0 h1
  · have : r ≤ 2 * ((r - 1) / 2) + 3 := by omega
    have := Nat.mul_le_mul_right cost this; omega
  · simp only [beq_iff_eq] at h1; subst h1; omega
  · have : r ≤ 2 * ((r - 2) / 2) + 4 := by omega
    have := Nat.mul_le_mul_right cost this; omega

lemma real_div_two_pow_nonneg (x : ℕ) (q : ℕ) : (0 : ℝ) ≤ (x : ℝ) / 2 ^ q := by positivity

lemma src_le (s side i : ℕ) (tp tm : ℕ → ℝ) (yt yf : ℕ → ℕ) (m : ℕ)
    (h : tp m ≤ (yt m : ℝ) / 2 ^ s ∧ tm m ≤ (yf m : ℝ) / 2 ^ s) :
    (if (i + 1) % 2 = 1 then (if side = 0 then tm else tp) else (if side = 0 then tp else tm)) m ≤
      (srcS side i yt yf m : ℝ) / 2 ^ s := by
  unfold srcS
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · have e : (i + 1) % 2 = 1 := by omega
    simp only [e, h0, ↓reduceIte]
    by_cases hs0 : side = 0 <;> simp only [hs0, ↓reduceIte] <;> first | exact h.1 | exact h.2
  · have e : ¬ (i + 1) % 2 = 1 := by omega
    have e' : ¬ i % 2 = 0 := by omega
    simp only [e, e', ↓reduceIte]
    by_cases hs0 : side = 0 <;> simp only [hs0, ↓reduceIte] <;> first | exact h.1 | exact h.2

lemma ind_eq_real (side i cost k : ℕ) :
    (if (i + 1 - 1) % 2 = side ∧ (if i + 1 = 1 then 0 else minCapOrd side (i + 1 - 1) cost) ≤ k ∧
        k < (i + 1 + 2) * cost + 1 then (1 : ℝ) else 0) =
      (((if i % 2 = side then indS side i cost k else 0 : ℕ)) : ℝ) := by
  have e1 : i + 1 - 1 = i := by omega
  have e2 : (if i + 1 = 1 then 0 else minCapOrd side (i + 1 - 1) cost) = indLo side i cost := by
    unfold indLo; rw [e1]; by_cases h : i = 0 <;> simp [h]
  have e3 : (i + 1 + 2) * cost + 1 = indHi i cost := by unfold indHi; ring
  rw [e2, e1, e3]; unfold indS
  by_cases hp : i % 2 = side <;> by_cases hlo : indLo side i cost ≤ k <;>
    by_cases hhi : k < indHi i cost <;> simp [hp, hlo, hhi]

lemma termS_cast (s side cost : ℕ) (E : List ℕ) (yt yf : ℕ → ℕ) (i k : ℕ) :
    (termS s side cost E yt yf i k : ℝ) =
      (E.getD i 0 : ℝ) * (((if minCapOrd side (i + 1) cost ≤ k then
          shiftF ((i + 1) * cost) (srcS side i yt yf) k else 0 : ℕ)) : ℝ) +
      (E.getD i 0 : ℝ) * 2 ^ s * (((if i % 2 = side then indS side i cost k else 0 : ℕ)) : ℝ) := by
  unfold termS; split_ifs <;> push_cast <;> ring

/-- The block numerator is at most the packed numerator, at scale `2^(2s)`. -/
theorem bSide_le (s side cost rMax : ℕ) (S : Finset ℕ) (tp tm : ℕ → ℝ) (E : List ℕ)
    (yt yf : ℕ → ℕ) (cs : List ℤ) (k : ℕ)
    (he_nn : ∀ r, 0 ≤ elemSymm gR S r)
    (he : ∀ r, 1 ≤ r → r ≤ rMax → elemSymm gR S r ≤ (cs.getD (r - 1) 0 : ℝ) / (S28 : ℝ))
    (hcs : ∀ i < cs.length, cs.getD i 0 * 2 ^ s ≤ (E.getD i 0 : ℤ) * S28)
    (hlen : E.length = cs.length)
    (hT : ∀ k' ≤ k, tp k' ≤ (yt k' : ℝ) / 2 ^ s ∧ tm k' ≤ (yf k' : ℝ) / 2 ^ s) :
    bSide gR cost rMax S tp tm side k ≤ (numGS s side cost E yt yf k : ℝ) / 2 ^ s / 2 ^ s := by
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have hS28 := S28_real_pos
  unfold bSide numGS
  push_cast
  rw [sum_Icc_one_eq_range, add_div, add_div, sum_div, sum_div]
  apply add_le_add
  · have h := hT k le_rfl
    unfold ysel
    rw [mul_div_assoc, div_self hs.ne', mul_one]
    split_ifs
    · exact h.1
    · exact h.2
  · refine sum_range_le_of_tail _ _ rMax E.length (fun i => by positivity) ?_ ?_
    · intro i hi hiL
      have hiL' : i < cs.length := hlen ▸ hiL
      -- coefficient bound
      have heE : elemSymm gR S (i + 1) ≤ (E.getD i 0 : ℝ) / 2 ^ s := by
        have h1 := he (i + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at h1
        have h2 : (cs.getD i 0 : ℝ) * 2 ^ s ≤ (E.getD i 0 : ℝ) * (S28 : ℝ) := by
          exact_mod_cast hcs i hiL'
        refine h1.trans ?_
        rw [div_le_div_iff₀ hS28 hs]; exact h2
      -- the shifted term
      have hAA : (if minCapOrd side (i + 1) cost ≤ k then
          (if (i + 1) % 2 = 1 then (if side = 0 then tm else tp) else (if side = 0 then tp else tm))
            (k - (i + 1) * cost) else 0) ≤
          (((if minCapOrd side (i + 1) cost ≤ k then
            shiftF ((i + 1) * cost) (srcS side i yt yf) k else 0 : ℕ) : ℝ)) / 2 ^ s := by
        by_cases hmc : minCapOrd side (i + 1) cost ≤ k
        · have hrc : (i + 1) * cost ≤ k := (mul_le_minCapOrd side (i + 1) cost (by omega)).trans hmc
          simp only [hmc, ↓reduceIte]
          rw [shiftF]; simp only [hrc, ↓reduceIte]
          exact src_le s side i tp tm yt yf _ (hT _ (Nat.sub_le _ _))
        · simp [hmc]
      have hBeq := ind_eq_real side i cost k
      have hterm := termS_cast s side cost E yt yf i k
      rw [hBeq, hterm]
      have hA'0 : (0 : ℝ) ≤ (((if minCapOrd side (i + 1) cost ≤ k then
          shiftF ((i + 1) * cost) (srcS side i yt yf) k else 0 : ℕ)) : ℝ) := Nat.cast_nonneg _
      have hB0 : (0 : ℝ) ≤ (((if i % 2 = side then indS side i cost k else 0 : ℕ)) : ℝ) := Nat.cast_nonneg _
      generalize ((if minCapOrd side (i + 1) cost ≤ k then
          shiftF ((i + 1) * cost) (srcS side i yt yf) k else 0 : ℕ) : ℝ) = A' at hAA hA'0 ⊢
      generalize (if minCapOrd side (i + 1) cost ≤ k then
          (if (i + 1) % 2 = 1 then (if side = 0 then tm else tp) else (if side = 0 then tp else tm))
            (k - (i + 1) * cost) else 0) = A at hAA
      generalize (((if i % 2 = side then indS side i cost k else 0 : ℕ)) : ℝ) = B at hB0 ⊢
      have hA'0' : (0 : ℝ) ≤ A' / 2 ^ s := div_nonneg hA'0 hs.le
      calc elemSymm gR S (i + 1) * (A + B)
          ≤ elemSymm gR S (i + 1) * (A' / 2 ^ s + B) :=
            mul_le_mul_of_nonneg_left (by linarith) (he_nn _)
        _ ≤ (E.getD i 0 : ℝ) / 2 ^ s * (A' / 2 ^ s + B) :=
            mul_le_mul_of_nonneg_right heE (by linarith)
        _ = ((E.getD i 0 : ℝ) * A' + (E.getD i 0 : ℝ) * 2 ^ s * B) / 2 ^ s / 2 ^ s := by
            field_simp
    · intro i hi hiL
      have h1 := he (i + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h1
      rw [List.getD_eq_default _ _ (by omega)] at h1
      have h0 : elemSymm gR S (i + 1) = 0 := le_antisymm (by rw [Int.cast_zero, zero_div] at h1; exact h1) (he_nn _)
      rw [h0, zero_mul]

/-- The packed state `Y` dominates the gap function of bins `1 .. z` at scale `2^s`, with slots
below `2^b`. -/
def Dom (W n s b si z : ℕ) (Y : ℕ × ℕ) : Prop :=
  ∃ yt yf : ℕ → ℕ, Y = (pk W (tab yt n), pk W (tab yf n)) ∧ (∀ k < n, yt k < 2 ^ b ∧ yf k < 2 ^ b) ∧
    ∀ k < n, (rosserExpectedGap gR (allPrimesOfBins si z)).1 k ≤ (yt k : ℝ) / 2 ^ s ∧
      (rosserExpectedGap gR (allPrimesOfBins si z)).2 k ≤ (yf k : ℝ) / 2 ^ s

lemma getD_eq_tail_getD (l : List ℤ) {r : ℕ} (hr : 1 ≤ r) : l.getD r 0 = l.tail.getD (r - 1) 0 := by
  cases l with
  | nil => simp
  | cons a t => obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩; simp

lemma gR_bin {si j : ℕ} {q : ℕ × ℕ} (hq : q ∈ binPrimeList si j) : 0 ≤ gR q.1 ∧ gR q.1 < 1 := by
  have hm := mem_oddPrimesInBin_iff.mp (mem_binPrimeList_iff.mp hq).1
  have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (show 3 ≤ q.1 by omega)
  unfold gR; constructor
  · exact div_nonneg zero_le_one (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

lemma gR_all {si z : ℕ} {q : ℕ × ℕ} (hq : q ∈ allPrimesOfBins si z) : 0 ≤ gR q.1 ∧ gR q.1 < 1 := by
  have h3 := (allPrimesOfBins_primes3 hq).2
  have h3R : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast h3
  unfold gR; constructor
  · exact div_nonneg zero_le_one (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

/-- Dividing a block bound by the survival product and rounding up twice stays above. -/
lemma le_outG (s side j : ℕ) (bp : BinP) (yt yf : ℕ → ℕ) (k : ℕ) (R P : ℝ) (hP : 0 < P)
    (hIP : (2 : ℝ) ^ s ≤ bp.IP * P)
    (hR : R * P ≤ (numGS s side j bp.E yt yf k : ℝ) / 2 ^ s / 2 ^ s) :
    R ≤ (outG s side j bp yt yf k : ℝ) / 2 ^ s := by
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  set X : ℝ := (numGS s side j bp.E yt yf k : ℝ)
  have hX : 0 ≤ X := Nat.cast_nonneg _
  have h1 : X / 2 ^ s ≤ (ceilF s (numGS s side j bp.E yt yf) k : ℝ) := div_le_ceilF s _ k
  have h2 : (bp.IP : ℝ) * (ceilF s (numGS s side j bp.E yt yf) k : ℝ) / 2 ^ s ≤
      (outG s side j bp yt yf k : ℝ) := by
    have := div_le_ceilF s (fun k => bp.IP * ceilF s (numGS s side j bp.E yt yf) k) k
    unfold outG; push_cast at this ⊢; exact this
  have hIP0 : (0 : ℝ) ≤ bp.IP := Nat.cast_nonneg _
  -- R ≤ X/2^s/2^s/P ≤ X/2^s/2^s · IP/2^s
  have h3 : R ≤ X / 2 ^ s / 2 ^ s / P := by rw [le_div_iff₀ hP]; exact hR
  have h4 : X / 2 ^ s / 2 ^ s / P ≤ X / 2 ^ s / 2 ^ s * (bp.IP / 2 ^ s) := by
    rw [div_le_iff₀ hP, mul_assoc]
    have hXs : 0 ≤ X / 2 ^ s / 2 ^ s := by positivity
    refine le_mul_of_one_le_right hXs ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hs, one_mul]; exact hIP
  have h5 : X / 2 ^ s / 2 ^ s * (bp.IP / 2 ^ s) ≤ (outG s side j bp yt yf k : ℝ) / 2 ^ s := by
    calc X / 2 ^ s / 2 ^ s * (bp.IP / 2 ^ s) = (bp.IP : ℝ) * (X / 2 ^ s) / 2 ^ s / 2 ^ s := by ring
      _ ≤ (bp.IP : ℝ) * (ceilF s (numGS s side j bp.E yt yf) k : ℝ) / 2 ^ s / 2 ^ s := by
          gcongr
      _ ≤ (outG s side j bp yt yf k : ℝ) / 2 ^ s := by gcongr
  linarith

/-- One valid bin step preserves domination. -/
theorem step_dom {bins18 : ℕ → PrimeBin18} {si cap j : ℕ} (W n s b : ℕ) (hW : 1 ≤ W) (hsW : s ≤ W)
    (hbW : b ≤ W) (hn : n = cap + 1) (hj : 1 ≤ j) (h2j : 2 * j ≤ cap)
    (hbv : PrimeBin18Valid si j (bins18 j)) (bp : BinP)
    (hbok : binOK bins18 s cap j (some bp) = true) (hok : okG W s b bp = true)
    (Y : ℕ × ℕ) (hD : Dom W n s b si (j - 1) Y)
    (hfit : fitsB W n b (stepG W n s j bp Y).1 = true ∧ fitsB W n b (stepG W n s j bp Y).2 = true) :
    Dom W n s b si j (stepG W n s j bp Y) := by
  obtain ⟨yt, yf, rfl, hy, hT⟩ := hD
  obtain ⟨hst, hlt⟩ := stepG_spec W n s b j hW hsW hbW bp hok yt yf hy
  rw [hst] at hfit ⊢
  refine ⟨outG s 0 j bp yt yf, outG s 1 j bp yt yf, rfl,
    fun k hk => ⟨fitsB_spec W n b hW hbW _ (hlt 0) hfit.1 k hk,
      fitsB_spec W n b hW hbW _ (hlt 1) hfit.2 k hk⟩, ?_⟩
  -- unpack the bin check
  unfold binOK at hbok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, bleInt_eq] at hbok
  obtain ⟨⟨hlenE, hcs⟩, hIPZ⟩ := hbok
  set cs := (binElemCoeffs18 (bins18 j) (cap / j)).tail with hcs_def
  set rest := allPrimesOfBins si (j - 1)
  set L := binPrimeList si j
  have hall : allPrimesOfBins si j = L ++ rest := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rfl
  have hrest_nn := rosserExpectedGap_nonneg (g := gR) rest (fun q hq => gR_all hq)
  have hblk := rosserExpectedGap_block_le (g := gR) (cost := j) (cap := cap) (by omega) h2j L rest
    (fun q hq => (mem_binPrimeList_iff.mp hq).2) (binPrimeList_nodup_fst si j)
    (fun q hq => gR_bin hq) hrest_nn
  have hS_eq : (L.map Prod.fst).toFinset = oddPrimesInBin (binLo si j) (binHi si j) := by
    ext p; simp only [L, List.mem_toFinset, List.mem_map, mem_binPrimeList_iff]
    constructor
    · rintro ⟨q, ⟨hp, _⟩, rfl⟩; exact hp
    · intro hp; exact ⟨(p, j), ⟨hp, rfl⟩, rfl⟩
  simp only [hS_eq] at hblk
  set Sb := oddPrimesInBin (binLo si j) (binHi si j)
  set P := ∏ p ∈ Sb, (1 - gR p)
  -- survival
  have hsurv_pos : (0 : ℝ) < ((bins18 j).survLo18 : ℝ) := by exact_mod_cast hbv.hSurvPos
  have hP_ge : ((bins18 j).survLo18 : ℝ) / (S28 : ℝ) ≤ P := hbv.hSurvLe
  have hP_pos : 0 < P := lt_of_lt_of_le (div_pos hsurv_pos S28_real_pos) hP_ge
  have hIP : (2 : ℝ) ^ s ≤ bp.IP * P := by
    have h1 : (S28 : ℝ) * 2 ^ s ≤ (bp.IP : ℝ) * ((bins18 j).survLo18 : ℝ) := by exact_mod_cast hIPZ
    have h2 : (bp.IP : ℝ) * (((bins18 j).survLo18 : ℝ) / (S28 : ℝ)) ≤ bp.IP * P :=
      mul_le_mul_of_nonneg_left hP_ge (Nat.cast_nonneg _)
    have h3 : (2 : ℝ) ^ s ≤ (bp.IP : ℝ) * (((bins18 j).survLo18 : ℝ) / (S28 : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ S28_real_pos]; linarith
    linarith
  -- coefficient bounds
  have he_nn : ∀ r, 0 ≤ elemSymm gR Sb r := fun r => elemSymm_nonneg (fun p hp => by
    have hm := mem_oddPrimesInBin_iff.mp hp
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    unfold gR; exact div_nonneg zero_le_one (by linarith)) r
  have he : ∀ r, 1 ≤ r → r ≤ cap / j → elemSymm gR Sb r ≤ (cs.getD (r - 1) 0 : ℝ) / (S28 : ℝ) := by
    intro r hr1 hr
    have h := (binElemCoeffs18_sound hbv r hr).2
    rw [getD_eq_tail_getD _ hr1] at h
    exact h
  have hcs' : ∀ i < cs.length, cs.getD i 0 * 2 ^ s ≤ (bp.E.getD i 0 : ℤ) * S28 := hcs
  have hTk : ∀ k < n, ∀ k' ≤ k, (rosserExpectedGap gR rest).1 k' ≤ (yt k' : ℝ) / 2 ^ s ∧
      (rosserExpectedGap gR rest).2 k' ≤ (yf k' : ℝ) / 2 ^ s := fun k hk k' hk' => hT k' (by omega)
  intro k hk
  have hkc : k ≤ cap := by omega
  rw [hall]
  constructor
  · refine le_outG s 0 j bp yt yf k _ P hP_pos hIP ?_
    refine (hblk.1 k hkc).trans ?_
    rw [blockGapNum_fst]
    exact bSide_le s 0 j (cap / j) Sb _ _ bp.E yt yf cs k he_nn he hcs' hlenE (hTk k hk)
  · refine le_outG s 1 j bp yt yf k _ P hP_pos hIP ?_
    refine (hblk.2 k hkc).trans ?_
    rw [blockGapNum_snd]
    exact bSide_le s 1 j (cap / j) Sb _ _ bp.E yt yf cs k he_nn he hcs' hlenE (hTk k hk)

/-- An empty bin leaves the gap function unchanged. -/
theorem skip_dom {bins18 : ℕ → PrimeBin18} {si j cap : ℕ} (W n s b : ℕ) (hj : 1 ≤ j)
    (hbv : PrimeBin18Valid si j (bins18 j)) (hbok : binOK bins18 s cap j none = true)
    (Y : ℕ × ℕ) (hD : Dom W n s b si (j - 1) Y) : Dom W n s b si j Y := by
  unfold binOK at hbok
  simp only [Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hbok
  have hbin_empty : oddPrimesInBin (binLo si j) (binHi si j) = ∅ := by
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨p, hp⟩
    have hsp_nil : (bins18 j).smallPrimes = [] := List.isEmpty_iff.mp hbok.1
    have hm := mem_oddPrimesInBin_iff.mp hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hgp_pos : 0 < (1 : ℝ) / ((p : ℝ) - 1) := div_pos one_pos (by linarith)
    have hmem_sdiff : p ∈ oddPrimesInBin (binLo si j) (binHi si j) \ (bins18 j).smallPrimes.toFinset := by
      simp [hsp_nil, hp]
    have hsum_ge : (1 : ℝ) / ((p : ℝ) - 1) ≤ ∑ q ∈ oddPrimesInBin (binLo si j) (binHi si j) \
        (bins18 j).smallPrimes.toFinset, (1 : ℝ) / ((q : ℝ) - 1) :=
      Finset.single_le_sum (f := fun q : ℕ => (1 : ℝ) / ((q : ℝ) - 1)) (fun q hq => by
        have hqm := mem_oddPrimesInBin_iff.mp (Finset.mem_sdiff.mp hq).1
        have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by omega)
        exact div_nonneg zero_le_one (by linarith)) hmem_sdiff
    have hle0 : ((bins18 j).restMassHi : ℝ) / (S28 : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hbok.2) S28_real_pos.le
    linarith [hbv.hRestMass]
  have hlist_nil : binPrimeList si j = [] := by
    unfold binPrimeList; rw [hbin_empty]; simp
  have heq : allPrimesOfBins si j = allPrimesOfBins si (j - 1) := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    show binPrimeList si (j' + 1) ++ allPrimesOfBins si j' = _
    rw [hlist_nil, List.nil_append]; rfl
  unfold Dom at hD ⊢; rw [heq]; exact hD

/-- A checked run of valid bins preserves domination. -/
theorem runG_dom {bins18 : ℕ → PrimeBin18} {si cap : ℕ} (W n s b : ℕ) (hW : 1 ≤ W) (hsW : s ≤ W)
    (hbW : b ≤ W) (hn : n = cap + 1) :
    ∀ (bs : List (Option BinP)) (j : ℕ) (Y Y' : ℕ × ℕ), 1 ≤ j → 2 * (j + bs.length - 1) ≤ cap →
      (∀ i, j ≤ i → i < j + bs.length → PrimeBin18Valid si i (bins18 i)) →
      binsOK bins18 s cap j bs = true → runG W n s b j bs Y = some Y' →
      Dom W n s b si (j - 1) Y → Dom W n s b si (j - 1 + bs.length) Y'
  | [], j, Y, Y', _, _, _, _, hr, hD => by
    simp only [runG, Option.some.injEq] at hr; subst hr; simpa using hD
  | ob :: bs, j, Y, Y', hj, hcap, hv, hb, hr, hD => by
    simp only [binsOK, Bool.and_eq_true] at hb
    have e : j - 1 + (ob :: bs).length = j + 1 - 1 + bs.length := by simp; omega
    rw [e]
    have hcap' : 2 * (j + 1 + bs.length - 1) ≤ cap := by simp at hcap; omega
    have hv' : ∀ i, j + 1 ≤ i → i < j + 1 + bs.length → PrimeBin18Valid si i (bins18 i) :=
      fun i h1 h2 => hv i (by omega) (by simp; omega)
    have hvj : PrimeBin18Valid si j (bins18 j) := hv j le_rfl (by simp)
    cases ob with
    | none =>
      simp only [runG] at hr
      refine runG_dom W n s b hW hsW hbW hn bs (j + 1) Y Y' (by omega) hcap' hv' hb.2 hr ?_
      simpa using skip_dom (cap := cap) W n s b hj hvj hb.1 Y hD
    | some bp =>
      simp only [runG] at hr
      split_ifs at hr with hc
      simp only [Bool.and_eq_true] at hc
      refine runG_dom W n s b hW hsW hbW hn bs (j + 1) _ Y' (by omega) hcap' hv' hb.2 hr ?_
      have h2j : 2 * j ≤ cap := by simp at hcap; omega
      simpa using step_dom W n s b hW hsW hbW hn hj h2j hvj bp hb.1 hc.1.1 Y hD ⟨hc.1.2, hc.2⟩

/-- The zero state dominates the empty gap function. -/
theorem dom_zero (W n s b si : ℕ) : Dom W n s b si 0 (0, 0) := by
  refine ⟨fun _ => 0, fun _ => 0, by rw [pk_tab_zero], fun k _ => ⟨Nat.two_pow_pos b, Nat.two_pow_pos b⟩,
    fun k _ => ?_⟩
  simp [allPrimesOfBins, rosserExpectedGap]

/-- Decoding a dominating state gives certified rows. -/
theorem rows_of_dom {W n s b si z cap : ℕ} (hbW : b ≤ W) (hn : n = cap + 1)
    {Y : ℕ × ℕ} (hD : Dom W n s b si z Y) :
    (rowsOf W n s Y).1.length = cap + 1 ∧ (rowsOf W n s Y).2.length = cap + 1 ∧
    (∀ k ≤ cap, 0 ≤ (rowsOf W n s Y).1.getD k (-1) ∧
      (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) (allPrimesOfBins si z)).1 k ≤
        ((rowsOf W n s Y).1.getD k (-1) : ℝ) / (S28 : ℝ)) ∧
    (∀ k ≤ cap, 0 ≤ (rowsOf W n s Y).2.getD k (-1) ∧
      (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) (allPrimesOfBins si z)).2 k ≤
        ((rowsOf W n s Y).2.getD k (-1) : ℝ) / (S28 : ℝ)) := by
  obtain ⟨yt, yf, rfl, hy, hT⟩ := hD
  have hbw : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hbW
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have hsZ : (0 : ℤ) < 2 ^ s := by positivity
  -- one row
  have key : ∀ (y : ℕ → ℕ), (∀ k < n, y k < 2 ^ b) → ∀ (T : ℕ → ℝ), (∀ k < n, T k ≤ (y k : ℝ) / 2 ^ s) →
      (rowOf W n s (pk W (tab y n))).length = cap + 1 ∧
      ∀ k ≤ cap, 0 ≤ (rowOf W n s (pk W (tab y n))).getD k (-1) ∧
        T k ≤ ((rowOf W n s (pk W (tab y n))).getD k (-1) : ℝ) / (S28 : ℝ) := by
    intro y hyb T hTy
    refine ⟨by simp [rowOf, hn], fun k hk => ?_⟩
    have hkn : k < n := by omega
    have hget : (rowOf W n s (pk W (tab y n))).getD k (-1) = ceilDiv ((y k : ℤ) * S28) (2 ^ s) := by
      unfold rowOf
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      congr 3
      exact pk_tab_slot W y n (fun k hk => lt_of_lt_of_le (hyb k hk) hbw) k hkn
    rw [hget]
    have hcd := self_le_ceilDiv_mul ((y k : ℤ) * S28) hsZ
    have hyS : (0 : ℤ) ≤ (y k : ℤ) * S28 := mul_nonneg (Nat.cast_nonneg _) S28_pos.le
    refine ⟨?_, ?_⟩
    · by_contra hneg; push Not at hneg
      have : ceilDiv ((y k : ℤ) * S28) (2 ^ s) * 2 ^ s < 0 := mul_neg_of_neg_of_pos hneg hsZ
      omega
    · refine (hTy k hkn).trans ?_
      have hcdR : (y k : ℝ) * (S28 : ℝ) ≤ (ceilDiv ((y k : ℤ) * S28) (2 ^ s) : ℝ) * 2 ^ s := by
        exact_mod_cast hcd
      rw [div_le_div_iff₀ hs S28_real_pos]; linarith
  have h1 := key yt (fun k hk => (hy k hk).1) _ (fun k hk => (hT k hk).1)
  have h2 := key yf (fun k hk => (hy k hk).2) _ (fun k hk => (hT k hk).2)
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

/-! ### The interface used by the certificates -/

/-- For valid bins `1 .. z`, the packed state dominates the gap function. -/
def PackedGapOK (bins18 : ℕ → PrimeBin18) (W n s b si z : ℕ) (Y : ℕ × ℕ) : Prop :=
  0 < si → (∀ j, 1 ≤ j → j ≤ z → PrimeBin18Valid si j (bins18 j)) → Dom W n s b si z Y

theorem packedGapOK_zero (bins18 : ℕ → PrimeBin18) (W n s b si : ℕ) :
    PackedGapOK bins18 W n s b si 0 (0, 0) := fun _ _ => dom_zero W n s b si

theorem packedGapOK_run {bins18 : ℕ → PrimeBin18} {si cap : ℕ} {W n s b : ℕ} (hW : 1 ≤ W)
    (hsW : s ≤ W) (hbW : b ≤ W) (hn : n = cap + 1) {z z' : ℕ} {bs : List (Option BinP)}
    {Y Y' : ℕ × ℕ} (hz : z + bs.length = z') (hcap : 2 * z' ≤ cap)
    (hb : binsOK bins18 s cap (z + 1) bs = true) (hr : runG W n s b (z + 1) bs Y = some Y')
    (h : PackedGapOK bins18 W n s b si z Y) : PackedGapOK bins18 W n s b si z' Y' := by
  intro hsi hv
  have hD := h hsi (fun j h1 h2 => hv j h1 (by omega))
  have := runG_dom W n s b hW hsW hbW hn bs (z + 1) Y Y' (by omega) (by omega)
    (fun i h1 h2 => hv i (by omega) (by omega)) hb hr (by simpa using hD)
  rw [show z + 1 - 1 + bs.length = z' by omega] at this
  exact this

theorem gapRowsOK_of_packed {bins18 : ℕ → PrimeBin18} {si z cap : ℕ} {W n s b : ℕ}
    (hbW : b ≤ W) (hn : n = cap + 1) {Y : ℕ × ℕ} (h : PackedGapOK bins18 W n s b si z Y) :
    GapRowsOK bins18 si z cap (rowsOf W n s Y) :=
  fun hsi hv => rows_of_dom hbW hn (h hsi hv)

theorem binsOK_drop {bins18 : ℕ → PrimeBin18} {s cap : ℕ} :
    ∀ (bs : List (Option BinP)) (j z : ℕ), binsOK bins18 s cap j bs = true →
      binsOK bins18 s cap (j + z) (bs.drop z) = true
  | [], j, z, _ => by simp [binsOK]
  | _ :: bs, j, 0, h => by simpa using h
  | _ :: bs, j, z + 1, h => by
    simp only [binsOK, Bool.and_eq_true] at h
    have := binsOK_drop bs (j + 1) z h.2
    simpa [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1 z] using this

theorem binsOK_take {bins18 : ℕ → PrimeBin18} {s cap : ℕ} :
    ∀ (bs : List (Option BinP)) (j d : ℕ), binsOK bins18 s cap j bs = true →
      binsOK bins18 s cap j (bs.take d) = true
  | [], j, d, _ => by simp [binsOK]
  | _ :: bs, j, 0, _ => by simp [binsOK]
  | _ :: bs, j, d + 1, h => by
    simp only [binsOK, Bool.and_eq_true] at h
    simp only [List.take_succ_cons, binsOK, Bool.and_eq_true]
    exact ⟨h.1, binsOK_take bs (j + 1) d h.2⟩

/-- A slice `curZ + 1 .. curZ + d` of a valid bin list from `1`. -/
theorem binsOK_slice {bins18 : ℕ → PrimeBin18} {s cap : ℕ} {bs : List (Option BinP)}
    (h : binsOK bins18 s cap 1 bs = true) (z d : ℕ) :
    binsOK bins18 s cap (z + 1) ((bs.drop z).take d) = true := by
  have := binsOK_take _ _ d (binsOK_drop bs 1 z h)
  rwa [Nat.add_comm 1 z] at this

/-- One sweep step: from a certified state at `z`, the checked run of the slice gives a
certified state at `z'`. -/
theorem packedGapOK_slice {bins18 : ℕ → PrimeBin18} {si cap : ℕ} {W n s b : ℕ} (hW : 1 ≤ W)
    (hsW : s ≤ W) (hbW : b ≤ W) (hn : n = cap + 1) {bs : List (Option BinP)}
    (hbs : binsOK bins18 s cap 1 bs = true) {z z' : ℕ} (hzz : z ≤ z') (hz' : z' ≤ bs.length)
    (hcap : 2 * z' ≤ cap) {Y Y' : ℕ × ℕ}
    (hr : runG W n s b (z + 1) ((bs.drop z).take (z' - z)) Y = some Y')
    (h : PackedGapOK bins18 W n s b si z Y) : PackedGapOK bins18 W n s b si z' Y' :=
  packedGapOK_run hW hsW hbW hn (by simp; omega) hcap (binsOK_slice hbs z (z' - z)) hr h

end BuchstabSwitchingK2.FiniteSlabs.PackedGap
