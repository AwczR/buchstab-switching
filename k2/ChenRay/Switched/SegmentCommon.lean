import ChenRay.Switched.SegmentScaled
import ChenRay.Switched.MassChunk

/-!
# The switched side at the ordinary side's sieve level

`switchedTripleSum` is antitone in `Z` (`switchedTripleSum_anti`): a larger `Z` sieves more and
allows fewer medium primes. Hence the bound of `switched_segment_scaled`, proved at
`Z' = exp(zU/10⁵)`, holds at every `Zc ≥ Z'`. The volume level is moved to `Zc` as well (the free level
`lzv = log Zc`), so the bound is `swHi · X · V_N(Zc)` at the same `Zc` as the ordinary side.

`switched_segment_common` does this for any real `Zc` with `zU/10⁵ ≤ log Zc ≤ log z_s`.
`ordCheck` (kernel-checked) and `zU_le_log_ordZ`, `yU_lt_ord` give the hypotheses for the ordinary level
`Zc = ⌈exp(Zo log N/4536)⌉₊ - 1` and for `exp(yU/10⁵) < exp(Yc log N/1512)`.
-/

namespace ChenRay.Switched

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support BuchstabSwitchingK2
  BuchstabSwitchingK2.FiniteSlabs Finset Fx
open scoped Classical
open Complex

lemma sievedPrimesReal_anti {N : ℕ} {Z1 Z2 : ℝ} (h : Z1 ≤ Z2) :
    sievedPrimesReal N Z2 ⊆ sievedPrimesReal N Z1 := by
  intro p hp
  simp only [sievedPrimesReal, Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, fun r hr hrZ => hp.2.2.2 r hr (hrZ.trans h)⟩

theorem switchedTripleSum_anti {N : ℕ} {Z1 Z2 : ℝ} (Y : ℝ) (h : Z1 ≤ Z2) :
    switchedTripleSum .linear N Z2 Y ≤ switchedTripleSum .linear N Z1 Y := by
  have hw : ∀ p ∈ sievedPrimesReal N Z1, 0 ≤ primeShiftWeight .linear N p := fun p hp => by
    simp only [sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp
    exact primeShiftWeight_nonneg .linear hp.2.1.one_le hp.1.le
  have hsub := sievedPrimesReal_anti (N := N) h
  unfold switchedTripleSum
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ?_
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => hw p (Finset.mem_filter.mp hp).1
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    refine ⟨hsub hp.1, ?_⟩
    obtain ⟨q, r, s, hq, hr, hs, hzq, hqy, hyr, hrs, he⟩ := hp.2
    exact ⟨q, r, s, hq, hr, hs, lt_of_le_of_lt h hzq, hqy, hyr, hrs, he⟩
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => hw p (Finset.mem_filter.mp hp).1
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hsub hp.1, hp.2⟩

theorem switched_segment_common (hGRH : CitedPremises.UpstreamGRHPremise) (hU : PSumUp) (hLow : PSumLow)
    {d : SegData} (hside : segSide d = true) (hsum : SumOK d) {e0 : ℕ} {rest : List ℕ}
    (hw : winCheck d e0 rest = true)
    {N : ℕ} (heven : Even N) (hN_pos : 0 < N)
    (h0 : (d.L0 : ℝ) / F ≤ Real.log N) (h1 : Real.log N ≤ (d.L1 : ℝ) / F) {Zc logZs a b v : ℝ}
    (hZc : 0 < Zc) (hzc : (edgeU e0 (Real.log N) : ℝ) / 100000 ≤ Real.log Zc)
    (ha2 : 2 ≤ a) (hlo : a ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ b)
    (hv_pos : 0 < v) (hv : v ≤ sieveVolume N Zc)
    (hzs : logZs ≤ (edgeU d.y (Real.log N) : ℝ) / 100000 - 1 / 100)
    (hzls : Real.log Zc ≤ logZs)
    {L : List PItem} (h : PrimeList N L) (hP : Prob L) (k : ℤ)
    (hset : (L.map PItem.p).toFinset =
      (Finset.range (Nat.floor (Real.exp logZs) + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N))
    (hz : ∀ y ∈ L, (y.p : ℝ) ≤ Real.exp logZs)
    {Tg : ℝ} (hT : 0 ≤ 1 + Tg) (hD : DelMass L k Tg)
    (rS ℓS : CoarseWindowU → ℝ) (nbS : CoarseWindowU → ℕ)
    (hbins : ∀ w ∈ segWins d.y d.es (Real.log N), 0 ≤ rS w ∧ 0 < ℓS w ∧ 1 ≤ rS w + (nbS w - 1) * ℓS w)
    {M0 MH M1 INFL : ℝ} (hM0 : M true k (L.map (scale (uw 0))) ≤ M0)
    (hMH : M true k (L.map (scale (uw 1))) ≤ MH) (hM1 : M true k (L.map (scale (uw 2))) ≤ M1)
    (hINFL : 0 ≤ INFL)
    (hsupp : ∀ d ∈ (toSieve h k).supp, (toSieve h k).wt d ≠ 0 → Real.log (d : ℝ) ≤ INFL) :
    switchedTripleSum .linear N Zc (Real.exp ((edgeU d.y (Real.log N) : ℝ) / 100000)) ≤
      ((2 * b / v) * Real.exp (logZs - a) +
        (1 + Tg) * ((Real.exp ((edgeU e0 (Real.log N) : ℝ) / 100000) - 1) /
          (Real.exp ((edgeU e0 (Real.log N) : ℝ) / 100000) - 2)) *
          RVexpr (Real.log Zc) logZs b * ((d.MN : ℝ) / (F : ℝ) ^ 3) +
        (2 * a * Real.exp (-a / 2) / v) *
          ((segWins d.y d.es (Real.log N)).map fun w => (1 / (w.facDen : ℝ)) *
            winE (winH ((w.qLoU : ℝ) / 100000) ((w.qHiU : ℝ) / 100000))
              (Real.exp ((w.qHiU : ℝ) / 100000))
              (winH ((w.rLoU : ℝ) / 100000) ((w.rHiU : ℝ) / 100000))
              (Real.exp ((w.rHiU : ℝ) / 100000))
              (envC w b (rS w) (ℓS w) (nbS w)) (envS w (rS w) (ℓS w) (nbS w))
              (envS w (rS w) (ℓS w) (nbS w)) M0 MH M1 INFL).sum) *
      (modeVolumeX .linear (N : ℝ) * sieveVolume N Zc) := by
  have hE : Real.exp (Real.log Zc) = Zc := Real.exp_log hZc
  have hanti := switchedTripleSum_anti (N := N) (Real.exp ((edgeU d.y (Real.log N) : ℝ) / 100000))
    (show Real.exp ((edgeU e0 (Real.log N) : ℝ) / 100000) ≤ Zc by
      rw [← hE]; exact Real.exp_le_exp.2 hzc)
  have hb := switched_segment_scaled hGRH hU hLow hside hsum hw heven hN_pos h0 h1 (lzv := Real.log Zc)
    ha2 hlo hhi hv_pos (by rw [hE]; exact hv) hzs hzc hzls h hP k hset hz hT hD rS ℓS nbS hbins
    hM0 hMH hM1 hINFL hsupp
  rw [hE] at hb
  exact hanti.trans hb

/-! ### The ordinary side's levels -/

lemma gap_ge {e L0 c D : ℕ} {G : ℝ} {L : ℝ} (hD : 0 < D) (hle : D * e ≤ c * F)
    (h : (G * D : ℝ) * F * F ≤ ((c * F - D * e : ℕ) : ℝ) * L0 * 100000)
    (h0 : (L0 : ℝ) / F ≤ L) (_hG : 0 ≤ G) :
    G / 100000 ≤ (c : ℝ) / D * L - (e : ℝ) / F * L := by
  have hF := F_pos
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  rw [Nat.cast_sub hle] at h; push_cast at h
  have hc : 0 ≤ (c : ℝ) / D - (e : ℝ) / F := by
    have : (D : ℝ) * e ≤ c * F := by exact_mod_cast hle
    rw [sub_nonneg, div_le_div_iff₀ hF hDR]; linarith
  have e1 : (c : ℝ) / D * L - (e : ℝ) / F * L = ((c : ℝ) / D - (e : ℝ) / F) * L := by ring
  rw [e1]
  have h2 : G / 100000 ≤ ((c : ℝ) / D - (e : ℝ) / F) * ((L0 : ℝ) / F) := by
    have e2 : ((c : ℝ) / D - (e : ℝ) / F) * ((L0 : ℝ) / F) = ((c : ℝ) * F - D * e) * L0 / (D * F * F) := by
      field_simp
    rw [e2, le_div_iff₀ (by positivity)]; nlinarith
  exact h2.trans (mul_le_mul_of_nonneg_left h0 hc)

theorem zU_le_log_ordZ {d : SegData} {e0 Zo Yc : ℕ} (hc : ordCheck d e0 Zo Yc = true) {L : ℝ}
    (h0 : (d.L0 : ℝ) / F ≤ L) :
    (edgeU e0 L : ℝ) / 100000 ≤ Real.log ((⌈Real.exp (Zo * L / 4536)⌉₊ - 1 : ℕ) : ℝ) := by
  simp only [ordCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hle, hg⟩, -⟩, -⟩, h19⟩ := hc
  have hF := F_pos
  have hL : 0 ≤ L := le_trans (by positivity) h0
  have hgap := gap_ge (G := 3) (D := 4536) (by norm_num) hle (by exact_mod_cast hg) h0 (by norm_num)
  have he := edge_hi (e := e0) hL
  set z := Real.exp (Zo * L / 4536) with hz
  have h19' : 19 ≤ (Zo : ℝ) * L / 4536 := by
    have : (19 * 4536 * F : ℝ) ≤ Zo * d.L0 := by exact_mod_cast h19
    have : 19 ≤ (Zo : ℝ) / 4536 * ((d.L0 : ℝ) / F) := by
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]; linarith
    have := this.trans (mul_le_mul_of_nonneg_left h0 (by positivity)); linarith
  have hz19 : Real.exp 19 ≤ z := Real.exp_le_exp.2 h19'
  have hbig : (100001 : ℝ) ≤ z := by
    have := Real.add_one_le_exp 19
    have h3 : (100001 : ℝ) ≤ Real.exp 19 := by
      have e19 : Real.exp 19 = Real.exp 1 ^ 19 := by rw [← Real.exp_nat_mul]; norm_num
      rw [e19]
      have : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      calc (100001 : ℝ) ≤ 2.7 ^ 19 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 19
    linarith
  have hceil : z - 1 ≤ ((⌈z⌉₊ - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ ⌈z⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h; rw [Nat.ceil_eq_zero] at h; linarith)
    rw [Nat.cast_sub h1]; push_cast; linarith [Nat.le_ceil z]
  have hlog : Real.log z - 1 / 100000 ≤ Real.log (z - 1) := by
    have hpos : 0 < z - 1 := by linarith
    have := Real.one_sub_inv_le_log_of_pos (show 0 < (z - 1) / z by positivity)
    rw [Real.log_div hpos.ne' (by linarith)] at this
    have hinv : ((z - 1) / z)⁻¹ = z / (z - 1) := by rw [inv_div]
    rw [hinv] at this
    have : z / (z - 1) ≤ 1 + 1 / 100000 := by
      rw [div_le_iff₀ hpos]; nlinarith
    linarith
  have hmono : Real.log (z - 1) ≤ Real.log ((⌈z⌉₊ - 1 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) hceil
  rw [hz, Real.log_exp] at hlog
  linarith

theorem yU_lt_ord {d : SegData} {e0 Zo Yc : ℕ} (hc : ordCheck d e0 Zo Yc = true) {L : ℝ}
    (h0 : (d.L0 : ℝ) / F ≤ L) :
    Real.exp ((edgeU d.y L : ℝ) / 100000) < Real.exp (Yc * L / 1512) := by
  simp only [ordCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨-, -⟩, hle⟩, hg⟩, -⟩ := hc
  have hF := F_pos
  have hL : 0 ≤ L := le_trans (by positivity) h0
  have hgap := gap_ge (G := 2) (D := 1512) (by norm_num) hle (by exact_mod_cast hg) h0 (by norm_num)
  have he := edge_hi (e := d.y) hL
  refine Real.exp_lt_exp.2 ?_
  have : (Yc : ℝ) * L / 1512 = (Yc : ℝ) / 1512 * L := by ring
  rw [this]; linarith

end ChenRay.Switched
