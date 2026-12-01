import ChenRay.Errors.SegmentBound

/-!
# `ord_segment_bound`

The ordinary score of an even `N` in a segment (`log N ∈ [L1, Λ L1]`) is at least
`X · V_N · (lowerMain - halfMain - sqT - endT - errOrd)`; see `Errors/Segment.lean` for the terms.
-/

namespace ChenRay.Errors

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support ChenRay.Labels ChenRay.Pack
  BuchstabSwitchingK2.FiniteSlabs Real

namespace OrdSeg

variable {S : OrdSeg}

lemma mem_bins_j (hS : S.Base) {j : ℕ} : j ∈ S.bins.map OBin.j ↔ S.jlo ≤ j ∧ j < S.Yc := by
  rw [hS.bins_j, List.mem_range'_1]; omega

/-! ## The medium primes -/

theorem medium_split (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (hL : LabelPremise) (hS : S.Valid) {N : ℕ} (heven : Even N) (C : S.Ctx N) {Y : ℝ}
    (hY : Y ≤ exp (S.Yc * Real.log N / 1512)) :
    ∑ q ∈ mediumPrimesReal N (S.Zs N) Y,
        ∑ p ∈ (sievedPrimesReal N (S.Zs N)).filter (fun p => q ∣ N - p),
          primeShiftWeight .linear N p ≤
      modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) *
        ((S.bins.map fun b => S.Hb b.j * (1 + b.Tp)).sum + (S.bins.map S.Ebin).sum) := by
  set L := Real.log N with hLdef
  set M := mediumPrimesReal N (S.Zs N) Y
  set F : ℕ → ℝ := fun q => sievedVonMangoldtDvd .linear N (S.Zs N) q
  have hLpos : 0 < L := by linarith [C.L_ge, hS.L1_ge]
  have h1 : ∑ q ∈ M, ∑ p ∈ (sievedPrimesReal N (S.Zs N)).filter (fun p => q ∣ N - p),
      primeShiftWeight .linear N p ≤ ∑ q ∈ M, F q :=
    Finset.sum_le_sum fun q _ => sum_sievedPrimes_dvd_le_vonMangoldt .linear q
  -- every medium prime has its index among the bins
  have hmaps : ∀ q ∈ M, idx L q ∈ (S.bins.map OBin.j).toFinset := by
    intro q hq
    simp only [M, mediumPrimesReal, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨-, hp, hndvd, hZq, hqY⟩ := hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hp.pos
    rw [List.mem_toFinset, mem_bins_j hS.toBase]
    have hzq : exp (S.Z * L / 4536) ≤ q := by
      by_contra h
      exact absurd ((C.Zs q).2 (lt_of_not_ge h)) (not_le.2 hZq)
    have hlo : (S.jlo : ℝ) * L / 1512 ≤ Real.log q := by
      have := Real.log_le_log (exp_pos _) hzq
      rw [log_exp] at this
      have hZ : (S.Z : ℝ) = 3 * S.jlo := by exact_mod_cast hS.Z_eq
      rw [hZ] at this; linarith
    have hhi : Real.log q < S.Yc * L / 1512 := by
      have hne : (q : ℝ) ≠ exp (S.Yc * L / 1512) := by
        intro hqe
        have h1 : (q : ℝ) ^ 1512 = (N : ℝ) ^ S.Yc := by
          rw [hqe, ← exp_nat_mul, ← Real.exp_log (show (0 : ℝ) < N by exact_mod_cast C.N_pos),
            ← exp_nat_mul]
          congr 1; simp only [L]; push_cast; ring
        have h2 : q ^ 1512 = N ^ S.Yc := by exact_mod_cast h1
        exact hndvd (hp.dvd_of_dvd_pow (h2 ▸ dvd_pow_self q (by norm_num)))
      have := Real.log_lt_log hq0 (lt_of_le_of_ne (hqY.trans hY) hne)
      rwa [log_exp] at this
    have hlog0 : 0 ≤ Real.log q := by linarith [show (0 : ℝ) ≤ S.jlo * L / 1512 by positivity]
    constructor
    · apply Nat.le_floor
      rw [le_div_iff₀ hLpos]; linarith
    · apply (Nat.floor_lt (by positivity)).2
      rw [div_lt_iff₀ hLpos]; linarith
  have h2 := Finset.sum_fiberwise_of_maps_to hmaps F
  have hnd : (S.bins.map OBin.j).Nodup := by rw [hS.bins_j]; exact List.nodup_range'
  rw [List.sum_toFinset _ hnd, List.map_map] at h2
  have h3 : ((S.bins.map ((fun j => ∑ q ∈ M with idx L q = j, F q) ∘ OBin.j))).sum ≤
      (S.bins.map fun b => modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) *
        (S.Hb b.j * (1 + b.Tp) + S.Ebin b)).sum := by
    apply List.sum_le_sum
    intro b hb
    have hjb : S.jlo ≤ b.j := ((mem_bins_j hS.toBase).1 (List.mem_map_of_mem hb)).1
    exact bin_part hGRH hL hS heven C hb hjb
  rw [List.sum_map_mul_left, List.sum_map_add] at h3
  linarith

/-! ## The squares -/

lemma Zs_ge (N : ℕ) : exp (S.Z * Real.log N / 4536) - 1 ≤ S.Zs N := by
  unfold Zs
  have h1 := Nat.le_ceil (exp (S.Z * Real.log N / 4536))
  have h2 : 1 ≤ ⌈exp (S.Z * Real.log N / 4536)⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith [exp_pos (S.Z * Real.log N / 4536)])
  rw [Nat.cast_sub h2, Nat.cast_one]; linarith

theorem square_part (hS : S.Base) {N : ℕ} (heven : Even N) (C : S.Ctx N) :
    ∑ q ∈ largePrimesReal N (S.Zs N),
        ∑ p ∈ (sievedPrimesReal N (S.Zs N)).filter (fun p => q ^ 2 ∣ N - p),
          primeShiftWeight .linear N p ≤
      modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) * S.sqT +
        Real.sqrt N * Real.log N := by
  have h := unsieved_square_tail_bound .linear heven C.N4 (Z := S.Zs N) (T := S.Zs N)
  rw [show modeWeightMax .linear = 1 from rfl, one_mul] at h
  have hX := X_nonneg N
  have hv := v_pos hS
  have hV := v_le hS heven C
  have hL42 := hS.L1_ge
  set L := Real.log N
  set r : ℝ := S.Z / 4536
  have hzL : exp (S.Z * L / 4536) = exp (r * L) := by congr 1; simp only [r]; ring
  have hz1 : exp (S.Z * S.L1 / 4536) = exp (r * S.L1) := by congr 1; simp only [r]; ring
  have hrL1 : 20 ≤ r * S.L1 := by have := hS.z_lo; simp only [r]; linarith
  have h3k : (3001 : ℝ) < exp (r * S.L1) :=
    three_thousand_lt_exp20.trans_le (exp_le_exp.2 hrL1)
  have hr0 : 0 ≤ r := by positivity
  have hzz : exp (r * S.L1) ≤ exp (r * L) := exp_le_exp.2 (mul_le_mul_of_nonneg_left C.L_ge hr0)
  have hZs := Zs_ge (S := S) N
  rw [hzL] at hZs
  have hsum := largePrimes_inv_sq_sum_le (N := N) (X := S.Zs N) (by linarith)
  have hinv : 1 / (S.Zs N - 1) ≤ 1 / (exp (r * L) - 2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  -- `L / (z - 2)` is nonincreasing
  have hdec : exp (-r * L) * (0 + 1 * L) ≤ exp (-r * S.L1) * (0 + 1 * S.L1) :=
    exp_lin_anti (by linarith) (by linarith) C.L_ge
  have hm := mul_le_mul_of_nonneg_right hdec (mul_pos (exp_pos (r * L)) (exp_pos (r * S.L1))).le
  have k1 : exp (-r * L) * (0 + 1 * L) * (exp (r * L) * exp (r * S.L1)) = L * exp (r * S.L1) := by
    rw [show exp (-r * L) * (0 + 1 * L) * (exp (r * L) * exp (r * S.L1)) =
      (exp (-r * L) * exp (r * L)) * L * exp (r * S.L1) by ring, ← exp_add]
    simp
  have k2 : exp (-r * S.L1) * (0 + 1 * S.L1) * (exp (r * L) * exp (r * S.L1)) =
      S.L1 * exp (r * L) := by
    rw [show exp (-r * S.L1) * (0 + 1 * S.L1) * (exp (r * L) * exp (r * S.L1)) =
      (exp (-r * S.L1) * exp (r * S.L1)) * S.L1 * exp (r * L) by ring, ← exp_add]
    simp
  rw [k1, k2] at hm
  have hq : L / (exp (r * L) - 2) ≤ S.L1 / (exp (r * S.L1) - 2) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [C.L_ge]
  have hsqD : S.sqT = S.L1 / (2 * S.v * (exp (S.Z * S.L1 / 4536) - 2)) := rfl
  rw [hz1] at hsqD
  have hA : S.L1 / (exp (r * S.L1) - 2) = S.v * (2 * S.sqT) := by
    rw [hsqD]; field_simp
  have hsq0 : 0 ≤ S.sqT := by
    rw [hsqD]; apply div_nonneg (by linarith); apply mul_nonneg (by positivity); linarith
  have hB : L / (exp (r * L) - 2) ≤ 2 * (sieveVolume N (S.Zs N) * S.sqT) := by
    have := mul_le_mul_of_nonneg_right hV hsq0
    rw [hA] at hq; linarith
  have hL0 : 0 ≤ L := by linarith [C.L_ge]
  have hC : L / 2 * (∑ q ∈ largePrimesReal N (S.Zs N), (1 : ℝ) / ((q : ℝ) ^ 2)) ≤
      L / 2 * (1 / (exp (r * L) - 2)) :=
    mul_le_mul_of_nonneg_left (hsum.trans hinv) (by positivity)
  have hD : L / 2 * (1 / (exp (r * L) - 2)) = (L / (exp (r * L) - 2)) / 2 := by ring
  rw [hD] at hC
  have hF : L / 2 * (∑ q ∈ largePrimesReal N (S.Zs N), (1 : ℝ) / ((q : ℝ) ^ 2)) ≤
      sieveVolume N (S.Zs N) * S.sqT := by linarith
  have hG := mul_le_mul_of_nonneg_right hF hX
  linarith

/-! ## The assembly -/

/-- **The ordinary side of a segment.** -/
theorem ord_segment_bound (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (hL : LabelPremise) (hP : T0Premise) (S : OrdSeg) (hS : S.Valid) {N : ℕ} (heven : Even N)
    (hN1 : S.L1 ≤ Real.log N) (hN2 : Real.log N ≤ S.Λ * S.L1) {Y : ℝ}
    (hY : Y ≤ exp (S.Yc * Real.log N / 1512)) :
    modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) *
        (S.lowerMain - S.halfMain - S.sqT - S.endT - S.errOrd) ≤
      ordinaryScore .linear N (S.Zs N) Y := by
  have C := ctx hP hS.toBase hN1 hN2
  have hlow := lower_part hGRH hL hS heven C
  have hmed := medium_split hGRH hL hS heven C hY
  have hsq := square_part hS.toBase heven C
  have hvm := vonMangoldt_sub_sievedPrimes_le .linear (show 2 ≤ N by have := C.N4; omega)
    (Z := S.Zs N)
  have hend := endpoint_discrepancy_le .linear (N := N) hS.L1_ge hN1 (v_pos hS.toBase) (v_le hS.toBase heven C)
  simp only [show modeWeightMax .linear = 1 from rfl, show modeNormConst .linear = 2 from rfl]
    at hvm hend
  have hL0 : 0 ≤ Real.log N := by linarith [hS.L1_ge]
  have hsq0 : 0 ≤ Real.sqrt N * Real.log N := mul_nonneg (Real.sqrt_nonneg _) hL0
  have hendT : S.endT = 3 * 1 * 2 * S.L1 / S.v * exp (-S.L1 / 2) := by unfold endT; ring
  have hE : S.errOrd = S.Elo + 1 / 2 * (S.bins.map S.Ebin).sum := rfl
  have hH : S.halfMain = 1 / 2 * (S.bins.map fun b => S.Hb b.j * (1 + b.Tp)).sum := rfl
  rw [hE, hH, hendT]
  unfold ordinaryScore
  linarith
end OrdSeg

end ChenRay.Errors
