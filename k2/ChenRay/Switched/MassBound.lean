import ChenRay.Switched.MassSpec

/-!
# Windows matching specifications: the mass bound

`spec_mass_le`: `2L · winMassL w (qCells s) (rCells s) L ≤ specVal s / F³` for `w` matching `s`.

`coarseWindowMass_le_spec`: for windows matching a list of specifications,
`log N · coarseWindowMass N wins ≤ (Σ_s specVal s / (f_s F³)) · N/2`.
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs Finset Fx
open scoped Classical

lemma dot_range' (hB gg : ℕ → ℕ) : ∀ (n b k M : ℕ), n ≤ M →
    dot ((List.range' b n).map hB) ((List.range' k M).map gg) =
      ∑ j ∈ Finset.range n, hB (b + j) * gg (k + j)
  | 0, b, k, M, _ => by simp [dot]
  | n + 1, b, k, M + 1, h => by
    rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, dot,
      dot_range' hB gg n (b + 1) (k + 1) M (by omega), Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show b + 1 + j = b + (j + 1) by omega, show k + 1 + j = k + (j + 1) by omega]

lemma tri_range' (hA hB gg : ℕ → ℕ) (n b : ℕ) : ∀ (nq a k M : ℕ), nq + n ≤ M →
    tri ((List.range' a nq).map hA) ((List.range' b n).map hB) ((List.range' k M).map gg) =
      ∑ m ∈ Finset.range nq, hA (a + m) * ∑ j ∈ Finset.range n, hB (b + j) * gg (k + m + j)
  | 0, a, k, M, _ => by simp [tri]
  | nq + 1, a, k, 0, h => by omega
  | nq + 1, a, k, M + 1, h => by
    rw [List.range'_succ, List.map_cons, tri, List.range'_succ, List.map_cons, List.tail_cons,
      tri_range' hA hB gg n b nq (a + 1) (k + 1) M (by omega), Finset.sum_range_succ',
      ← List.map_cons, ← List.range'_succ, dot_range' hB gg n b k (M + 1) (by omega)]
    simp only [Nat.add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show a + 1 + m = a + (m + 1) by omega]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show k + 1 + m + j = k + (m + 1) + j by omega]

lemma lsum_range' {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ (a n : ℕ), ((List.range' a n).map f).sum = ∑ i ∈ Finset.range n, f (a + i)
  | a, 0 => by simp
  | a, n + 1 => by
    rw [List.range'_succ, List.map_cons, List.sum_cons, lsum_range' f (a + 1) n,
      Finset.sum_range_succ', add_comm]
    simp only [Nat.add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show a + 1 + i = a + (i + 1) by omega]

theorem spec_mass_le {hg L0 L1 : ℕ} {s : WSpec} (hok : SpecOK L0 L1 hg s) {L : ℝ}
    (h0 : (L0 : ℝ) / F ≤ L) (h1 : L ≤ (L1 : ℝ) / F) {w : CoarseWindowU} (hw : WinRel hg L s w) :
    2 * L * winMassL w (qCells hg L s) (rCells hg L s) L ≤ (specVal L0 L1 hg s : ℝ) / (F : ℝ) ^ 3 := by
  have hF := F_pos
  have hok' := hok
  obtain ⟨hq1, hr1, _, _, _, _, _, _, hq19, hr19⟩ := hok'
  have hL : 0 ≤ L := le_trans (by positivity) h0
  unfold winMassL qCells rCells specVal Alist Blist Glist
  simp only [List.map_map, Function.comp_def]
  rw [lsum_range', tri_range' _ _ _ _ _ _ _ _ _ le_rfl]
  simp only [lsum_range']
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  have hi19 : 19 * F * F ≤ (s.iq0 + m) * hg * L0 :=
    le_trans hq19 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  have hj19 : 19 * F * F ≤ (s.ir0 + j) * hg * L0 :=
    le_trans hr19 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  have hc : winH (cellAt hg L (s.iq0 + m)).1 (cellAt hg L (s.iq0 + m)).2 ≤
      (hN (s.iq0 + m) L0 L1 hg : ℝ) / F := hN_sound (by omega) (hu0_of hi19) h0 h1
  have hd : winH (cellAt hg L (s.ir0 + j)).1 (cellAt hg L (s.ir0 + j)).2 ≤
      (hN (s.ir0 + j) L0 L1 hg : ℝ) / F := hN_sound (by omega) (hu0_of hj19) h0 h1
  have hg2 := pair_cell_le hok h0 h1 hw (s.iq0 + m) (s.ir0 + j)
  rw [show s.iq0 + m + (s.ir0 + j) = s.iq0 + s.ir0 + m + j by omega] at hg2
  have hc0 : 0 ≤ winH (cellAt hg L (s.iq0 + m)).1 (cellAt hg L (s.iq0 + m)).2 :=
    winH_nonneg (lt_of_lt_of_le (by norm_num) (ge19_of hi19 h0))
  have hd0 : 0 ≤ winH (cellAt hg L (s.ir0 + j)).1 (cellAt hg L (s.ir0 + j)).2 :=
    winH_nonneg (lt_of_lt_of_le (by norm_num) (ge19_of hj19 h0))
  have hG0 : 0 ≤ 2 * L * cellG L w (cellAt hg L (s.iq0 + m)) (cellAt hg L (s.ir0 + j)) :=
    mul_nonneg (by positivity) (cellG_nonneg _ _ _ _)
  have hab := mul_le_mul hc hd hd0 (hc0.trans hc)
  have := mul_le_mul hab hg2 hG0 (mul_nonneg (hc0.trans hc) (hd0.trans hd))
  calc 2 * L * (winH (cellAt hg L (s.iq0 + m)).1 (cellAt hg L (s.iq0 + m)).2 *
        winH (cellAt hg L (s.ir0 + j)).1 (cellAt hg L (s.ir0 + j)).2 *
        cellG L w (cellAt hg L (s.iq0 + m)) (cellAt hg L (s.ir0 + j)))
      = winH (cellAt hg L (s.iq0 + m)).1 (cellAt hg L (s.iq0 + m)).2 *
        winH (cellAt hg L (s.ir0 + j)).1 (cellAt hg L (s.ir0 + j)).2 *
        (2 * L * cellG L w (cellAt hg L (s.iq0 + m)) (cellAt hg L (s.ir0 + j))) := by ring
    _ ≤ _ := this
    _ = _ := by ring

/-- A point above lattice cell `a` and below the top of cell `a+n-1` lies in some cell. -/
lemma cell_cover {hL : ℝ} (hpos : 0 < hL) {a n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hlo : a * hL < x)
    (hhi : x ≤ (a + n) * hL + 2 / 100000) :
    ∃ i ∈ List.range' a n, i * hL < x ∧ x ≤ (i + 1) * hL + 2 / 100000 := by
  by_cases hx : x ≤ (a + n) * hL
  · set t := x / hL with ht
    have hta : (a : ℝ) < t := by rw [ht, lt_div_iff₀ hpos]; exact hlo
    have htn : t ≤ (a + n : ℕ) := by rw [ht, div_le_iff₀ hpos]; push_cast; exact hx
    have hc1 : a < ⌈t⌉₊ := Nat.lt_ceil.mpr hta
    have hc2 : ⌈t⌉₊ ≤ a + n := Nat.ceil_le.mpr htn
    refine ⟨⌈t⌉₊ - 1, List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · have hlt : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one (le_trans (by positivity) hta.le)
      have : ((⌈t⌉₊ - 1 : ℕ) : ℝ) = (⌈t⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [this]
      have h2 : ((⌈t⌉₊ : ℝ) - 1) < t := by linarith
      rw [ht, lt_div_iff₀ hpos] at h2; exact h2
    · have : ((⌈t⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈t⌉₊ : ℝ) := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [this]
      have h2 : t ≤ ⌈t⌉₊ := Nat.le_ceil t
      rw [ht, div_le_iff₀ hpos] at h2; linarith
  · refine ⟨a + n - 1, List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · have : ((a + n - 1 : ℕ) : ℝ) = (a : ℝ) + n - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; push Not at hx; nlinarith
    · have : ((a + n - 1 : ℕ) : ℝ) + 1 = (a : ℝ) + n := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; exact hhi

lemma cells_cover {hg : ℕ} {L : ℝ} (hpos : 0 < (hg : ℝ) / F * L) {a n : ℕ} (hn : 1 ≤ n)
    {lo hi : ℕ} (hlo : (a : ℝ) * ((hg : ℝ) / F) * L ≤ (lo : ℝ) / 100000)
    (hhi : (hi : ℝ) / 100000 ≤ ((a : ℝ) + n) * ((hg : ℝ) / F) * L + 2 / 100000) (N : ℕ) :
    ∀ q ∈ (Finset.Ioc (Nat.floor (Real.exp ((lo : ℝ) / 100000)))
        (Nat.floor (Real.exp ((hi : ℝ) / 100000)))).filter (fun p => p.Prime ∧ ¬ p ∣ N),
      ∃ c ∈ (List.range' a n).map (cellAt hg L), InCell c q := by
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
  obtain ⟨⟨h1, h2⟩, -⟩ := hq
  have h1' : Real.exp ((lo : ℝ) / 100000) < q := (Nat.floor_lt (Real.exp_pos _).le).mp h1
  have h2' : (q : ℝ) ≤ Real.exp ((hi : ℝ) / 100000) :=
    le_trans (Nat.cast_le.mpr h2) (Nat.floor_le (Real.exp_pos _).le)
  have hq0 : (0 : ℝ) < q := lt_trans (Real.exp_pos _) h1'
  have hx1 : (lo : ℝ) / 100000 < Real.log q := by
    rw [Real.lt_log_iff_exp_lt hq0]; exact h1'
  have hx2 : Real.log q ≤ (hi : ℝ) / 100000 := by
    rw [Real.log_le_iff_le_exp hq0]; exact h2'
  obtain ⟨i, hi, hc1, hc2⟩ := cell_cover (a := a) hpos hn (x := Real.log q)
    (by rw [← mul_assoc]; linarith) (by rw [← mul_assoc]; linarith)
  refine ⟨cellAt hg L i, List.mem_map.mpr ⟨i, hi, rfl⟩, ?_, ?_⟩
  · show Real.exp ((i : ℝ) * ((hg : ℝ) / F) * L) < q
    rw [← Real.lt_log_iff_exp_lt hq0, mul_assoc]; exact hc1
  · show (q : ℝ) ≤ Real.exp (((i : ℝ) + 1) * ((hg : ℝ) / F) * L + 2 / 100000)
    rw [← Real.log_le_iff_le_exp hq0, mul_assoc]; exact hc2

/-- One window matching one specification. -/
theorem win_spec_le (hGRH : CitedPremises.UpstreamGRHPremise) (hU : PSumUp) (hL : PSumLow)
    {N : ℕ} (hN : 0 < N) {hg L0 L1 : ℕ} {s : WSpec} (hok : SpecOK L0 L1 hg s)
    (h0 : (L0 : ℝ) / F ≤ Real.log N) (h1 : Real.log N ≤ (L1 : ℝ) / F) {w : CoarseWindowU}
    (hw : WinRel hg (Real.log N) s w) :
    Real.log N * ((1 / (w.facDen : ℝ)) * ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w,
      ∑ s ∈ coarseWinS N w, coarseWinWS w s *
        (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
      (specVal L0 L1 hg s : ℝ) / ((s.f : ℝ) * (F : ℝ) ^ 3) * ((N : ℝ) / 2) := by
  have hF := F_pos
  have hok' := hok
  obtain ⟨_, _, hnq, hnr, _, hf, _, h60, hq19, hr19⟩ := hok'
  have hw' := hw
  obtain ⟨hfd, hqlo, hqhi, hrlo, hrhi, htpLo, -, -, -⟩ := hw'
  have hlog : 0 ≤ Real.log N := le_trans (by positivity) h0
  have hgpos : 0 < hg := by
    rcases Nat.eq_zero_or_pos hg with h | h
    · rw [h, Nat.mul_zero, Nat.zero_mul] at hq19
      have : 0 < 19 * F * F := by unfold F; positivity
      omega
    · exact h
  have hq19r := ge19_of hq19 h0
  have hpos : 0 < (hg : ℝ) / F * Real.log N := by
    have : 0 < (s.iq0 : ℝ) * ((hg : ℝ) / F) * Real.log N := by linarith
    have hi : (0 : ℝ) < s.iq0 := by
      rcases (Nat.cast_nonneg s.iq0 : (0 : ℝ) ≤ _).lt_or_eq with h | h
      · exact h
      · rw [← h] at this; simp at this
    rw [mul_assoc] at this
    exact pos_of_mul_pos_right this hi.le
  have htp : 60 ≤ wTp w := by
    have := H60_of h60
    unfold H60 at this
    have hm : (s.sp : ℝ) / F * ((L0 : ℝ) / F) ≤ (s.sp : ℝ) / F * Real.log N :=
      mul_le_mul_of_nonneg_left h0 (by positivity)
    linarith
  have hcq : ∀ c ∈ qCells hg (Real.log N) s, 19 ≤ c.1 := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    have hi' := (List.mem_range'_1.mp hi).1
    exact ge19_of (le_trans hq19 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi'))) h0
  have hcr : ∀ c ∈ rCells hg (Real.log N) s, 19 ≤ c.1 := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    have hi' := (List.mem_range'_1.mp hi).1
    exact ge19_of (le_trans hr19 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi'))) h0
  have hb := window_mass_le hGRH hU hL hN w htp _ _ hcq hcr
    (cells_cover hpos hnq hqlo hqhi N) (cells_cover hpos hnr hrlo hrhi N)
  have hm := spec_mass_le hok h0 h1 hw
  rw [hfd]
  have hfR : (0 : ℝ) < s.f := by exact_mod_cast hf
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  calc Real.log N * ((1 / (s.f : ℝ)) * ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w,
        ∑ s ∈ coarseWinS N w, coarseWinWS w s *
          (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re)
      ≤ Real.log N * ((1 / (s.f : ℝ)) *
          ((N : ℝ) * winMassL w (qCells hg (Real.log N) s) (rCells hg (Real.log N) s) (Real.log N))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) hlog
    _ = (1 / (s.f : ℝ)) * (2 * Real.log N *
          winMassL w (qCells hg (Real.log N) s) (rCells hg (Real.log N) s) (Real.log N)) *
          ((N : ℝ) / 2) := by ring
    _ ≤ (1 / (s.f : ℝ)) * ((specVal L0 L1 hg s : ℝ) / (F : ℝ) ^ 3) * ((N : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)
    _ = _ := by field_simp

/-- The specification total, `Σ_s specVal s / (f_s F³)`. -/
noncomputable def specTot (L0 L1 hg : ℕ) (specs : List WSpec) : ℝ :=
  (specs.map fun s => (specVal L0 L1 hg s : ℝ) / ((s.f : ℝ) * (F : ℝ) ^ 3)).sum

theorem coarseWindowMass_le_spec (hGRH : CitedPremises.UpstreamGRHPremise) (hU : PSumUp)
    (hL : PSumLow) {N : ℕ} (hN : 0 < N) {hg L0 L1 : ℕ} (specs : List WSpec)
    (hok : ∀ s ∈ specs, SpecOK L0 L1 hg s)
    (h0 : (L0 : ℝ) / F ≤ Real.log N) (h1 : Real.log N ≤ (L1 : ℝ) / F) (wins : List CoarseWindowU)
    (hrel : List.Forall₂ (WinRel hg (Real.log N)) specs wins) :
    Real.log N * coarseWindowMass N wins ≤ specTot L0 L1 hg specs * ((N : ℝ) / 2) := by
  unfold coarseWindowMass specTot
  induction hrel with
  | nil => simp
  | @cons s w ss ws hsw _ ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, add_mul]
    exact add_le_add (win_spec_le hGRH hU hL hN (hok s (by simp)) h0 h1 hsw)
      (ih fun s' hs' => hok s' (List.mem_cons_of_mem _ hs'))

end ChenRay.Switched
