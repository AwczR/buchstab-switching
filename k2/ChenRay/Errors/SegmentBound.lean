import ChenRay.Errors.Segment

/-!
# Proof of `ord_segment_bound`

See `Errors/Segment.lean` for the statement of the terms.
-/

namespace ChenRay.Errors

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support ChenRay.Labels ChenRay.Pack
  BuchstabSwitchingK2.FiniteSlabs Real

namespace OrdSeg

variable {S : OrdSeg}

/-- The facts at the level `z = exp(Z log N / 4536)` of an `N` in the segment. -/
structure Ctx (S : OrdSeg) (N : ℕ) : Prop where
  N_pos : 0 < N
  N4 : 4 ≤ N
  L_ge : S.L1 ≤ Real.log N
  z_ge : exp 20 ≤ exp (S.Z * Real.log N / 4536)
  zl_ge : Real.log (exp (S.Z * Real.log N / 4536)) ≤ S.zl
  z_le : exp (S.Z * Real.log N / 4536) ≤ exp 54
  t_le : ((S.t0 : ℚ) : ℝ) ≤ endpoint (gOf (primesDesc (exp (S.Z * Real.log N / 4536))))
    (primesDesc (exp (S.Z * Real.log N / 4536))).length
  Zs : ∀ r : ℕ, (r : ℝ) ≤ S.Zs N ↔ (r : ℝ) < exp (S.Z * Real.log N / 4536)

theorem ctx (hP : T0Premise) (hS : S.Valid) {N : ℕ} (hN1 : S.L1 ≤ Real.log N)
    (hN2 : Real.log N ≤ S.Λ * S.L1) : S.Ctx N := by
  have hc := hS.t0_ok
  unfold t0Chk at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hzl54⟩, -⟩ := hc
  have hL42 := hS.L1_ge
  have hlog : 0 < Real.log N := by linarith
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hlog; simp at hlog
    · exact h
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN4 : 4 ≤ N := by
    have : (4 : ℝ) < N := by
      have h1 : exp (Real.log N) = N := exp_log hNR
      have h2 : (4 : ℝ) < exp 2 := by
        have := add_one_le_exp (2 : ℝ)
        have h3 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
        have h4 := Real.exp_one_gt_d9
        nlinarith
      calc (4 : ℝ) < exp 2 := h2
        _ ≤ exp (Real.log N) := exp_le_exp.2 (by linarith)
        _ = N := h1
    exact_mod_cast this.le
  have hZR : (0 : ℝ) ≤ S.Z := Nat.cast_nonneg _
  have hzl1 : (S.Z : ℝ) * S.L1 / 4536 ≤ S.Z * Real.log N / 4536 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN1 hZR) (by norm_num)
  have hzl2 : (S.Z : ℝ) * Real.log N / 4536 ≤ S.zl := le_trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN2 hZR) (by norm_num)) hS.z_hi
  have hz1 : exp 20 ≤ exp (S.Z * Real.log N / 4536) := exp_le_exp.2 (hS.z_lo.trans hzl1)
  have hz2 : Real.log (exp (S.Z * Real.log N / 4536)) ≤ S.zl := by rw [log_exp]; exact hzl2
  refine ⟨hN0, hN4, hN1, hz1, hz2, exp_le_exp.2 (hzl2.trans (by exact_mod_cast hzl54)),
    t0_ge_chk hP hS.t0_ok hz1 hz2, ?_⟩
  exact Zs_ceil (exp_pos _)

theorem segHyp (hS : S.Valid) {N : ℕ} (C : S.Ctx N) {K : ℤ} {R : ℝ} (hK : (S.Z : ℤ) + 1 ≤ K)
    (hR : S.a * K + smallSlack S.a S.js ≤ R) :
    SegHyp (exp (S.Z * Real.log N / 4536)) S.Z S.js S.zl S.t0 K R :=
  ⟨C.z_ge, C.z_le, hS.Z_pos, hS.Z_le, C.zl_ge, hS.js_small, hS.js_sorted, C.t_le, hS.js_le, hS.js_Z,
    hK, hR⟩

lemma v_pos (hS : S.Valid) : 0 < S.v := by
  unfold v; have := hS.t0_pos; have := hS.vs_pos; positivity

lemma v_le (hS : S.Valid) {N : ℕ} (heven : Even N) (C : S.Ctx N) :
    S.v ≤ sieveVolume N (S.Zs N) := by
  have := sieveVolume_ge heven C.z_ge hS.Z_pos hS.Z_le hS.js_small C.Zs C.t_le
    (by exact_mod_cast hS.t0_pos.le) hS.vs_le
  simpa [v] using this

lemma Mom_nonneg (hS : S.Valid) {N : ℕ} (C : S.Ctx N) (ε : Bool) (K : ℤ) :
    0 ≤ S.Mom (exp (S.Z * Real.log N / 4536)) ε K := by
  have H := itemHyp_real (N := 2) even_two C.z_ge hS.Z_pos hS.Z_le hS.js_small
    (Zs_ceil (exp_pos _))
  unfold Mom
  apply M_nonneg
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  intro c hc
  unfold scale at hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
  exact mul_nonneg (uw_nonneg _ _) (H.prob.1 y hy c' hc')

lemma Tab_nonneg (hS : S.Valid) {N : ℕ} (C : S.Ctx N) (ε : Bool) (k : ℕ) :
    0 ≤ S.Tab (exp (S.Z * Real.log N / 4536)) ε k := by
  have H := itemHyp_real (N := 2) even_two C.z_ge hS.Z_pos hS.Z_le hS.js_small
    (Zs_ceil (exp_pos _))
  unfold Tab
  rw [← scale_real hS.Z_pos hS.Z_le]
  exact foldr_nonneg_valid (fun _ _ => le_rfl) _ (scale_gR_valid H) ε k

lemma Sbin_nonneg {j : ℕ} (hj : 1 ≤ j) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ Sbin j L := by
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  unfold Sbin
  have h1 : 0 ≤ Real.log (((j : ℝ) + 1) / j) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have : 0 ≤ (1 / 25 : ℝ) *
    ((j * L / 1512) * exp (-(j * L / 1512) / 2) + ((j + 1) * L / 1512) * exp (-((j + 1) * L / 1512) / 2)
      + (L / 1512) * ((j * L / 1512) + 1) * exp (-(j * L / 1512) / 2)) := by positivity
  linarith

/-! ## The lower sieve -/

theorem lower_part (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (hL : LabelPremise) (hS : S.Valid) {N : ℕ} (heven : Even N) (C : S.Ctx N) :
    modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) * (S.lowerMain - S.Elo) ≤
      sievedVonMangoldt .linear N (S.Zs N) := by
  have SH := segHyp hS C hS.Klo_ge hS.Rlo_ge
  have hRN : S.Rlo ≤ Real.log N := hS.Rlo_le.trans C.L_ge
  have h := ord_lower_real hGRH hL SH heven C.Zs (hS.L1_ge.trans C.L_ge) hRN
    (hS.Tm_ok _ C.z_ge C.zl_ge)
  have hM := hS.Mlo_ok _ C.z_ge C.zl_ge
  have hM0 := Mom_nonneg hS C false S.Klo
  have hv := v_pos hS
  have hV := v_le hS heven C
  have hX : 0 ≤ modeVolumeX .linear (N : ℝ) := X_nonneg N
  set L := Real.log N
  set c := max (3127 / 500 : ℝ) (43 / 80 * S.Rlo)
  have hc : 3127 / 500 ≤ c := le_max_left _ _
  have hdec : exp (-(1 / 2) * L) * (c + 1 / 800 * L) ≤ exp (-(1 / 2) * S.L1) * (c + 1 / 800 * S.L1) :=
    exp_lin_anti (by linarith [hS.L1_ge]) (by linarith [hS.L1_ge]) C.L_ge
  have he : errC N S.Rlo = modeVolumeX .linear (N : ℝ) * (2 * (exp (-(1 / 2) * L) * (c + 1 / 800 * L))) := by
    rw [errC_eq C.N_pos]
    simp only [c, L]
    congr 1
    rw [show -Real.log N / 2 = -(1 / 2) * Real.log N by ring,
      show Real.log N / 800 = 1 / 800 * Real.log N by ring]
    ring
  have hE : errC N S.Rlo * S.Mom (exp (S.Z * Real.log N / 4536)) false S.Klo ≤
      modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) * S.Elo := by
    have hEloD : S.Elo = 2 * S.Mlo / S.v * (exp (-(1 / 2) * S.L1) * (c + 1 / 800 * S.L1)) := rfl
    have hElo : S.v * S.Elo = 2 * S.Mlo * (exp (-(1 / 2) * S.L1) * (c + 1 / 800 * S.L1)) := by
      rw [hEloD]; field_simp
    have hElo0 : 0 ≤ S.Elo := by
      rw [hEloD]; have := hM0.trans hM
      exact mul_nonneg (div_nonneg (by linarith) hv.le)
        (mul_nonneg (exp_pos _).le (by linarith [hS.L1_ge]))
    rw [he]
    have hq : 0 ≤ exp (-(1 / 2) * L) * (c + 1 / 800 * L) := by
      have : 0 ≤ L := by linarith [hS.L1_ge, C.L_ge]
      positivity
    calc modeVolumeX .linear (N : ℝ) * (2 * (exp (-(1 / 2) * L) * (c + 1 / 800 * L))) *
          S.Mom (exp (S.Z * Real.log N / 4536)) false S.Klo
        ≤ modeVolumeX .linear (N : ℝ) * (2 * (exp (-(1 / 2) * L) * (c + 1 / 800 * L))) * S.Mlo :=
          mul_le_mul_of_nonneg_left hM (by positivity)
      _ ≤ modeVolumeX .linear (N : ℝ) * (2 * (exp (-(1 / 2) * S.L1) * (c + 1 / 800 * S.L1))) * S.Mlo := by
          apply mul_le_mul_of_nonneg_right _ (hM0.trans hM)
          exact mul_le_mul_of_nonneg_left (by linarith) hX
      _ = modeVolumeX .linear (N : ℝ) * (S.v * S.Elo) := by rw [hElo]; ring
      _ ≤ modeVolumeX .linear (N : ℝ) * (sieveVolume N (S.Zs N) * S.Elo) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV hElo0) hX
      _ = _ := by ring
  have hMom : S.Mom (exp (S.Z * Real.log N / 4536)) false S.Klo =
      M false S.Klo ((realPItems (exp (S.Z * L / 4536)) S.Z S.js).map (scale (uw 0))) := rfl
  rw [← hMom] at h
  unfold lowerMain
  linarith

/-! ## The q-bins -/

/-- The bin index of `q` at `log N = L`. -/
noncomputable def idx (L : ℝ) (q : ℕ) : ℕ := ⌊1512 * Real.log q / L⌋₊

lemma inBin_of_idx {L : ℝ} (hL : 0 < L) {q : ℕ} (hq : q.Prime) :
    InBin (idx L q) L q := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
  have hq0 : (0 : ℝ) < q := by linarith
  have hlog : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hx : 0 ≤ 1512 * Real.log q / L := by positivity
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one (1512 * Real.log q / L)
  unfold idx
  set j := ⌊1512 * Real.log q / L⌋₊
  refine ⟨hq, ?_, ?_⟩
  · rw [← exp_log hq0]
    apply exp_le_exp.2
    rw [le_div_iff₀ hL] at h1
    rw [div_le_iff₀ (by norm_num)]; linarith
  · rw [← exp_log hq0]
    apply exp_lt_exp.2
    rw [div_lt_iff₀ hL] at h2
    rw [lt_div_iff₀ (by norm_num)]; linarith

/-- The GRH error of one bin, bounded at `L1`. -/
theorem bin_err (hS : S.Valid) {N : ℕ} (heven : Even N) (C : S.Ctx N) {b : OBin}
    (hb : b ∈ S.bins) (hj1 : 1 ≤ b.j) (bin_j : ((b.j : ℝ) + 1) / 1512 ≤ 1 / 3) {n : ℕ}
    (hcard : (n : ℝ) ≤ exp (((b.j : ℝ) + 1) * Real.log N / 1512) * Sbin b.j S.L1) :
    (n : ℝ) * errC N (((b.j : ℝ) + 1) * Real.log N / 1512 + b.R) *
        S.Mom (exp (S.Z * Real.log N / 4536)) true b.K ≤
      modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) * S.Ebin b := by
  have hL42 := hS.L1_ge
  have hX := X_nonneg N
  have hv := v_pos hS
  have hV := v_le hS heven C
  have hSb := Sbin_nonneg hj1 (show 0 ≤ S.L1 by linarith)
  have hM := hS.bin_Mp b hb _ C.z_ge C.zl_ge
  have hM0 := Mom_nonneg hS C true b.K
  have hMp : 0 ≤ b.Mp := hM0.trans hM
  have hL0 : 0 ≤ Real.log N := by linarith [C.L_ge]
  set L := Real.log N
  set lq := ((b.j : ℝ) + 1) * L / 1512
  have hlq0 : 0 ≤ lq := by positivity
  set c := max (3127 / 500 : ℝ) (43 / 80 * b.R)
  set r := 1 / 2 - ((b.j : ℝ) + 1) / 1512
  set s := 43 / 80 * (((b.j : ℝ) + 1) / 1512) + 1 / 800
  have hc : 3127 / 500 ≤ c := le_max_left _ _
  have hr : 1 / 6 ≤ r := by simp only [r]; linarith
  have hs : s ≤ 1 / 5 := by simp only [s]; nlinarith
  have hs0 : 0 ≤ s := by simp only [s]; positivity
  have h6 : 6 ≤ c + s * S.L1 := by
    have := mul_nonneg hs0 (show (0 : ℝ) ≤ S.L1 by linarith); linarith
  have h6L : 0 ≤ c + s * L := by
    have := mul_nonneg hs0 hL0; linarith
  have hdec : exp (-r * L) * (c + s * L) ≤ exp (-r * S.L1) * (c + s * S.L1) :=
    exp_lin_anti (by linarith) (by nlinarith [mul_le_mul hr h6 (by norm_num) (by linarith)]) C.L_ge
  have herr : errC N (lq + b.R) ≤ modeVolumeX .linear (N : ℝ) *
      (2 * exp (-Real.log N / 2) * (c + s * L)) := by
    rw [errC_eq C.N_pos]
    apply mul_le_mul_of_nonneg_left _ hX
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 := max_add_le (3127 / 500 : ℝ) (43 / 80 * b.R) (43 / 80 * lq) (by positivity)
    have h2 : 43 / 80 * (lq + b.R) = 43 / 80 * b.R + 43 / 80 * lq := by ring
    rw [h2]
    have h3 : c + s * L = max (3127 / 500 : ℝ) (43 / 80 * b.R) + 43 / 80 * lq + L / 800 := by
      simp only [c, s, lq]; ring
    rw [h3]; linarith
  have hexp : exp lq * exp (-Real.log N / 2) = exp (-r * L) := by
    rw [← exp_add]; congr 1; simp only [lq, r, L]; ring
  have hEbD : S.Ebin b = 2 * Sbin b.j S.L1 * b.Mp / S.v * (exp (-r * S.L1) * (c + s * S.L1)) := rfl
  have hEb : S.v * S.Ebin b = 2 * Sbin b.j S.L1 * b.Mp * (exp (-r * S.L1) * (c + s * S.L1)) := by
    rw [hEbD]; field_simp
  have hEb0 : 0 ≤ S.Ebin b := by
    rw [hEbD]
    exact mul_nonneg (div_nonneg (by positivity) hv.le) (mul_nonneg (exp_pos _).le (by linarith))
  have hE0 := errC_nonneg N (lq + b.R)
  have hA : (n : ℝ) * errC N (lq + b.R) * S.Mom (exp (S.Z * L / 4536)) true b.K
      ≤ (exp lq * Sbin b.j S.L1) * (modeVolumeX .linear (N : ℝ) *
          (2 * exp (-Real.log N / 2) * (c + s * L))) * b.Mp :=
    mul_le_mul (mul_le_mul hcard herr hE0 (by positivity)) hM hM0 (by positivity)
  have hB : (exp lq * Sbin b.j S.L1) * (modeVolumeX .linear (N : ℝ) *
          (2 * exp (-Real.log N / 2) * (c + s * L))) * b.Mp =
      modeVolumeX .linear (N : ℝ) * (2 * Sbin b.j S.L1 * b.Mp *
          ((exp lq * exp (-Real.log N / 2)) * (c + s * L))) := by ring
  have hC : 2 * Sbin b.j S.L1 * b.Mp * ((exp lq * exp (-Real.log N / 2)) * (c + s * L)) ≤
      S.v * S.Ebin b := by
    rw [hexp, hEb]
    exact mul_le_mul_of_nonneg_left hdec (by positivity)
  have hD : S.v * S.Ebin b ≤ sieveVolume N (S.Zs N) * S.Ebin b :=
    mul_le_mul_of_nonneg_right hV hEb0
  calc _ ≤ _ := hA
    _ = _ := hB
    _ ≤ modeVolumeX .linear (N : ℝ) * (sieveVolume N (S.Zs N) * S.Ebin b) :=
        mul_le_mul_of_nonneg_left (hC.trans hD) hX
    _ = _ := by ring

theorem bin_part (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (hL : LabelPremise) (hS : S.Valid) {N : ℕ} (heven : Even N) (C : S.Ctx N) {Y : ℝ}
    {b : OBin} (hb : b ∈ S.bins) (hjb : S.jlo ≤ b.j) :
    ∑ q ∈ (mediumPrimesReal N (S.Zs N) Y).filter (fun q => idx (Real.log N) q = b.j),
        sievedVonMangoldtDvd .linear N (S.Zs N) q ≤
      modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) * (S.Hb b.j * (1 + b.Tp) + S.Ebin b) := by
  set L := Real.log N with hLdef
  set B := (mediumPrimesReal N (S.Zs N) Y).filter (fun q => idx L q = b.j)
  have hL42 := hS.L1_ge
  have hLpos : 0 < L := by linarith [C.L_ge]
  have hj1 : 1 ≤ b.j := by have := hS.Z_eq; have := hS.Z_pos; omega
  have hjR : (1 : ℝ) ≤ b.j := by exact_mod_cast hj1
  have hja : 8 ≤ (b.j : ℝ) * S.L1 / 1512 := by
    have h1 : (S.jlo : ℝ) ≤ b.j := by exact_mod_cast hjb
    have h2 : (S.Z : ℝ) = 3 * S.jlo := by exact_mod_cast hS.Z_eq
    have := hS.z_lo
    rw [h2] at this
    have h3 : (3 * (S.jlo : ℝ)) * S.L1 / 4536 = S.jlo * S.L1 / 1512 := by ring
    rw [h3] at this
    have : (S.jlo : ℝ) * S.L1 / 1512 ≤ b.j * S.L1 / 1512 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by linarith)) (by norm_num)
    linarith
  have hInB : ∀ q ∈ B, InBin b.j L q := by
    intro q hq
    obtain ⟨hqm, hqj⟩ := Finset.mem_filter.1 hq
    have hqp : q.Prime := (Finset.mem_filter.1 hqm).2.1
    rw [← hqj]; exact inBin_of_idx hLpos hqp
  have hjj : ((b.j : ℝ) + 1) / 1512 ≤ 1 / 3 := by
    have := hS.bin_j b hb
    rw [div_le_iff₀ (by norm_num)]
    have : (3 : ℝ) * (b.j + 1) ≤ 1512 := by exact_mod_cast this
    linarith
  set lq := ((b.j : ℝ) + 1) * L / 1512
  have hlq0 : 0 ≤ lq := by positivity
  have hRN : lq + b.R ≤ Real.log N := by
    have := hS.bin_RL b hb
    have h1 : S.L1 * (1 - ((b.j : ℝ) + 1) / 1512) ≤ L * (1 - ((b.j : ℝ) + 1) / 1512) :=
      mul_le_mul_of_nonneg_right C.L_ge (by linarith)
    simp only [lq]
    nlinarith
  have hQ : ∀ q ∈ B, q.Prime ∧ ¬ q ∣ N ∧ S.Zs N < q ∧ Real.log q ≤ lq := by
    intro q hq
    have hqm := (Finset.mem_filter.1 hq).1
    simp only [mediumPrimesReal, Finset.mem_filter, Finset.mem_range] at hqm
    obtain ⟨hp, h1, h2⟩ := hInB q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hp.pos
    refine ⟨hp, hqm.2.2.1, hqm.2.2.2.1, ?_⟩
    have := Real.log_lt_log hq0 h2
    rw [log_exp] at this
    exact this.le
  have SH := segHyp hS C (hS.bin_K b hb) (hS.bin_R b hb)
  have h := ord_upper_sum_real hGRH hL SH heven C.Zs (hL42.trans C.L_ge)
    (hS.bin_Tp b hb _ C.z_ge C.zl_ge) B hQ hRN
  -- main term
  have htot : ∑ q ∈ B, 1 / (Nat.totient q : ℝ) = ∑ q ∈ B, 1 / ((q : ℝ) - 1) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Nat.totient_prime (hQ q hq).1, Nat.cast_sub (hQ q hq).1.one_le, Nat.cast_one]
  have hrec := bin_recip_le hGRH hj1 hja C.L_ge B hInB
  rw [htot] at h
  have hTp0 : 0 ≤ 1 + b.Tp := by
    have := (Tab_nonneg hS C true b.K.toNat).trans (hS.bin_Tp b hb _ C.z_ge C.zl_ge)
    linarith
  have hX := X_nonneg N
  have hv := v_pos hS
  have hV := v_le hS heven C
  have hV0 : 0 ≤ sieveVolume N (S.Zs N) := hv.le.trans hV
  have hmain : (∑ q ∈ B, 1 / ((q : ℝ) - 1)) * modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) *
      (1 + b.Tp) ≤ modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) * (S.Hb b.j * (1 + b.Tp)) := by
    have := mul_le_mul_of_nonneg_right hrec (mul_nonneg (mul_nonneg hX hV0) hTp0)
    unfold Hb
    nlinarith
  -- error term
  have hcard := bin_card_le hGRH hj1 hja C.L_ge B hInB
  have herrT : (B.card : ℝ) * errC N (lq + b.R) * S.Mom (exp (S.Z * Real.log N / 4536)) true b.K ≤
      modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) * S.Ebin b :=
    bin_err hS heven C hb hj1 hjj hcard
  have hMom : S.Mom (exp (S.Z * Real.log N / 4536)) true b.K =
      M true b.K ((realPItems (exp (S.Z * Real.log N / 4536)) S.Z S.js).map (scale (uw 0))) := rfl
  rw [← hMom] at h
  linarith

end OrdSeg

end ChenRay.Errors
