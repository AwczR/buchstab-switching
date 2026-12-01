import ChenRay.Errors.SegmentFinal

/-!
# The scale-covariant ordinary bound of a ray segment

`OrdSeg.Valid` bounds the support levels and the moments with the cost-to-log factor
`a = zl / (Z (1 - η))` at the *top* of the segment. Its GRH remainders carry `e^{a K - L/2}`
evaluated at `L = L1`, a loss of a factor `Λ` in `a K`: harmless for `Λ ≤ 1.04`, fatal for the
upward chain (`Λ` up to `1.5`).

`OrdSeg.ValidS` works at the `N`-relative factor `a_N = log z_N / (Z (1 - η)) = log N / c0`,
`c0 = 4536 (1 - 1/2000)`:

* the support levels are `R = ρ log N` with `ρ ≥ K / c0` (`Rlo`, `b.R` now hold `ρ`), so
  `a_N K + smallSlack a_N js ≤ R` for every `N` (`slack`: the small-prime slack vanishes for
  `a ≥ L1/c0`);
* the moments are bounded by `Mom ≤ e^{a_N K} M` (two packed runs, at the bottom and the top of
  the segment, and `segM_interp`), hence by `e^{ρ log N} M`;
* the GRH remainders are `e^{-(1/2 - ρ) L} (c + s L)`-shaped, nonincreasing in `L ≥ L1` once
  `(1/2 - ρ) L1 ≥ 1`, and evaluated at `L1`:

  `EloS = 2 Mlo/v · e^{-(1/2 - ρ) L1} (max(3127/500, 43/80 ρ L1) + L1/800)`,
  `EbinS = 2 Sbin Mp/v · e^{-(1/2 - (j+1)/1512 - ρ) L1} (max(3127/500, 43/80 ρ L1) + (43/80 (j+1)/1512 + 1/800) L1)`.

`ord_segment_boundS` is `ord_segment_bound` with `errOrdS` for `errOrd`.
-/

namespace ChenRay.Errors

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support ChenRay.Labels ChenRay.Pack
  BuchstabSwitchingK2.FiniteSlabs Real

namespace OrdSeg

variable (S : OrdSeg)

/-- `c0 = 4536 (1 - 1/2000)`: `a_N = log N / c0`. -/
noncomputable def c0 : ℝ := 4536 * (1 - 1 / 2000)

/-- The hypotheses of the scale-covariant certificate (`Rlo`, `b.R` are the multipliers `ρ`). -/
structure ValidS extends Base S : Prop where
  Rlo_ge : (S.Klo : ℝ) / c0 ≤ S.Rlo
  Rlo_r : 1 ≤ (1 / 2 - S.Rlo) * S.L1
  slack : ∀ a : ℝ, S.L1 / c0 ≤ a → smallSlack a S.js ≤ 0
  Mlo_ok : ∀ z, exp 20 ≤ z → S.Z * S.L1 / 4536 ≤ Real.log z → Real.log z ≤ S.zl →
    S.Mom z false S.Klo ≤ exp (Real.log z / (S.Z * (1 - 1 / 2000)) * S.Klo) * S.Mlo
  bin_R : ∀ b ∈ S.bins, (b.K : ℝ) / c0 ≤ b.R
  bin_r : ∀ b ∈ S.bins, 1 ≤ (1 / 2 - ((b.j : ℝ) + 1) / 1512 - b.R) * S.L1
  bin_Mp : ∀ b ∈ S.bins, ∀ z, exp 20 ≤ z → S.Z * S.L1 / 4536 ≤ Real.log z → Real.log z ≤ S.zl →
    S.Mom z true b.K ≤ exp (Real.log z / (S.Z * (1 - 1 / 2000)) * b.K) * b.Mp

noncomputable def EloS : ℝ :=
  2 * S.Mlo / S.v * (exp (-(1 / 2 - S.Rlo) * S.L1) *
    (max (3127 / 500) (43 / 80 * (S.Rlo * S.L1)) + 1 / 800 * S.L1))

noncomputable def EbinS (b : OBin) : ℝ :=
  2 * Sbin b.j S.L1 * b.Mp / S.v *
    (exp (-(1 / 2 - ((b.j : ℝ) + 1) / 1512 - b.R) * S.L1) *
      (max (3127 / 500) (43 / 80 * (b.R * S.L1)) + (43 / 80 * (((b.j : ℝ) + 1) / 1512) + 1 / 800) * S.L1))

noncomputable def errOrdS : ℝ := S.EloS + 1 / 2 * (S.bins.map S.EbinS).sum

variable {S}

lemma max_scale {A B L1 L : ℝ} (hA : 0 ≤ A) (hL1 : 0 < L1) (hL : L1 ≤ L) :
    max A (B * L) ≤ L / L1 * max A (B * L1) := by
  have hq : 1 ≤ L / L1 := by rw [le_div_iff₀ hL1]; linarith
  have hq0 : 0 ≤ L / L1 := by linarith
  apply max_le
  · calc A ≤ L / L1 * A := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hq0
  · calc B * L = L / L1 * (B * L1) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hq0

/-- `a_N = log z_N / (Z (1 - η)) = log N / c0`. -/
lemma aN_eq (hS : S.Base) (N : ℕ) :
    Real.log (exp (S.Z * Real.log N / 4536)) / (S.Z * (1 - 1 / 2000)) = Real.log N / c0 := by
  have hZ : (0 : ℝ) < S.Z := by exact_mod_cast hS.Z_pos
  rw [log_exp]; unfold c0; field_simp

/-- The standing hypotheses at the exact level `zl = log z_N`, support level `ρ log N`. -/
theorem segHypS (hS : S.ValidS) {N : ℕ} (C : S.Ctx N) {K : ℤ} {ρ : ℝ} (hK : (S.Z : ℤ) + 1 ≤ K)
    (hρ : (K : ℝ) / c0 ≤ ρ) :
    SegHyp (exp (S.Z * Real.log N / 4536)) S.Z S.js (Real.log (exp (S.Z * Real.log N / 4536)))
      S.t0 K (ρ * Real.log N) := by
  refine ⟨C.z_ge, hS.Z_pos, hS.Z_le, le_rfl, hS.js_small, hS.js_sorted, C.t_le, hS.js_le, hS.js_Z,
    hK, ?_⟩
  rw [aN_eq hS.toBase]
  have hL0 : 0 ≤ Real.log N := by linarith [C.L_ge, hS.L1_ge]
  have hc0 : (0 : ℝ) < c0 := by unfold c0; norm_num
  have ha : S.L1 / c0 ≤ Real.log N / c0 := div_le_div_of_nonneg_right C.L_ge hc0.le
  have h1 := hS.slack _ ha
  have h2 : Real.log N / c0 * K ≤ ρ * Real.log N := by
    have := mul_le_mul_of_nonneg_right hρ hL0
    calc Real.log N / c0 * K = (K : ℝ) / c0 * Real.log N := by ring
      _ ≤ _ := this
  linarith

/-- The moments at `z_N`: `Mom ≤ e^{ρ log N} M`. -/
lemma mom_le (hS : S.ValidS) {N : ℕ} (C : S.Ctx N) {ε : Bool} {K : ℤ} (hK : 0 ≤ K) {ρ M : ℝ}
    (hρ : (K : ℝ) / c0 ≤ ρ) (hM0 : 0 ≤ M)
    (h : S.Mom (exp (S.Z * Real.log N / 4536)) ε K ≤
      exp (Real.log (exp (S.Z * Real.log N / 4536)) / (S.Z * (1 - 1 / 2000)) * K) * M) :
    S.Mom (exp (S.Z * Real.log N / 4536)) ε K ≤ exp (ρ * Real.log N) * M := by
  rw [aN_eq hS.toBase] at h
  refine h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) hM0)
  have hL0 : 0 ≤ Real.log N := by linarith [C.L_ge, hS.L1_ge]
  have := mul_le_mul_of_nonneg_right hρ hL0
  calc Real.log N / c0 * K = (K : ℝ) / c0 * Real.log N := by ring
    _ ≤ _ := this

lemma zlo_le (hS : S.ValidS) {N : ℕ} (C : S.Ctx N) :
    S.Z * S.L1 / 4536 ≤ Real.log (exp (S.Z * Real.log N / 4536)) := by
  rw [log_exp]
  have hZ : (0 : ℝ) ≤ S.Z := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left C.L_ge hZ) (by norm_num)

/-! ## The lower sieve -/

theorem lower_partS (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (hL : LabelPremise) (hS : S.ValidS) {N : ℕ} (heven : Even N) (C : S.Ctx N) :
    modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) * (S.lowerMain - S.EloS) ≤
      sievedVonMangoldt .linear N (S.Zs N) := by
  have hL42 := hS.L1_ge
  set L := Real.log N with hLdef
  have hLL : S.L1 ≤ L := C.L_ge
  have hL0 : 0 < L := by linarith
  set ρ := S.Rlo
  have hρ := hS.Rlo_ge
  have hr := hS.Rlo_r
  have hρ0 : 0 ≤ ρ := by
    have hK : (0 : ℝ) ≤ S.Klo := by
      have := hS.Klo_ge; have : (0 : ℤ) ≤ S.Klo := by omega
      exact_mod_cast this
    have : (0 : ℝ) ≤ (S.Klo : ℝ) / c0 := div_nonneg hK (by unfold c0; norm_num)
    linarith
  have hρ2 : ρ ≤ 1 / 2 := by
    by_contra h; push Not at h
    have : (1 / 2 - ρ) * S.L1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  have SH := segHypS hS C hS.Klo_ge hρ
  have hRN : ρ * L ≤ Real.log N := by nlinarith
  have h := ord_lower_real hGRH hL SH heven C.Zs (hL42.trans hLL) hRN (hS.Tm_ok _ C.z_ge C.zl_ge)
  have hM0 := Mom_nonneg hS.toBase C false S.Klo
  have hKlo0 : (0 : ℤ) ≤ S.Klo := by have := hS.Klo_ge; omega
  have hraw := hS.Mlo_ok _ C.z_ge (zlo_le hS C) C.zl_ge
  have hMlo0 : 0 ≤ S.Mlo := (mul_nonneg_iff_of_pos_left (exp_pos _)).1 (hM0.trans hraw)
  have hMlo : S.Mom (exp (S.Z * L / 4536)) false S.Klo ≤ exp (ρ * L) * S.Mlo :=
    mom_le hS C hKlo0 hρ hMlo0 hraw
  have hv := v_pos hS.toBase
  have hV := v_le hS.toBase heven C
  have hX : 0 ≤ modeVolumeX .linear (N : ℝ) := X_nonneg N
  set c := max (3127 / 500 : ℝ) (43 / 80 * (ρ * S.L1)) with hcdef
  have hc : 3127 / 500 ≤ c := le_max_left _ _
  set s := c / S.L1 + 1 / 800 with hsdef
  have hs0 : 0 < s := by have : 0 < c / S.L1 := div_pos (by linarith) (by linarith); linarith
  have hsL1 : s * S.L1 = c + 1 / 800 * S.L1 := by simp only [s]; field_simp
  -- the remainder at N
  have hmax : max (3127 / 500 : ℝ) (43 / 80 * (ρ * L)) + L / 800 ≤ 0 + s * L := by
    have h1 := max_scale (A := 3127 / 500) (B := 43 / 80 * ρ) (by norm_num) (by linarith) hLL
    have e1 : 43 / 80 * (ρ * L) = 43 / 80 * ρ * L := by ring
    have e2 : 43 / 80 * ρ * S.L1 = 43 / 80 * (ρ * S.L1) := by ring
    rw [e1]; rw [e2] at h1
    have e3 : L / S.L1 * c = c / S.L1 * L := by ring
    simp only [s]; nlinarith
  have hdec : exp (-(1 / 2 - ρ) * L) * (0 + s * L) ≤ exp (-(1 / 2 - ρ) * S.L1) * (0 + s * S.L1) :=
    exp_lin_anti (by nlinarith) (by nlinarith) hLL
  have he : errC N (ρ * L) = modeVolumeX .linear (N : ℝ) *
      (2 * exp (-L / 2) * (max (3127 / 500 : ℝ) (43 / 80 * (ρ * L)) + L / 800)) := by
    rw [errC_eq C.N_pos]
  have hEloD : S.EloS = 2 * S.Mlo / S.v * (exp (-(1 / 2 - ρ) * S.L1) * (c + 1 / 800 * S.L1)) := rfl
  have hElo0 : 0 ≤ S.EloS := by
    rw [hEloD]
    exact mul_nonneg (div_nonneg (by linarith) hv.le) (mul_nonneg (exp_pos _).le (by nlinarith))
  have hE : errC N (ρ * L) * S.Mom (exp (S.Z * L / 4536)) false S.Klo ≤
      modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) * S.EloS := by
    rw [he]
    have hq : 0 ≤ max (3127 / 500 : ℝ) (43 / 80 * (ρ * L)) + L / 800 := by
      have := le_max_left (3127 / 500 : ℝ) (43 / 80 * (ρ * L)); linarith
    have hexp : exp (-L / 2) * exp (ρ * L) = exp (-(1 / 2 - ρ) * L) := by
      rw [← exp_add]; congr 1; ring
    calc modeVolumeX .linear (N : ℝ) * (2 * exp (-L / 2) *
            (max (3127 / 500 : ℝ) (43 / 80 * (ρ * L)) + L / 800)) * S.Mom (exp (S.Z * L / 4536)) false S.Klo
        ≤ modeVolumeX .linear (N : ℝ) * (2 * exp (-L / 2) *
            (max (3127 / 500 : ℝ) (43 / 80 * (ρ * L)) + L / 800)) * (exp (ρ * L) * S.Mlo) :=
          mul_le_mul_of_nonneg_left hMlo (by positivity)
      _ = modeVolumeX .linear (N : ℝ) * (2 * S.Mlo) * ((exp (-L / 2) * exp (ρ * L)) *
            (max (3127 / 500 : ℝ) (43 / 80 * (ρ * L)) + L / 800)) := by ring
      _ ≤ modeVolumeX .linear (N : ℝ) * (2 * S.Mlo) * (exp (-(1 / 2 - ρ) * L) * (0 + s * L)) := by
          rw [hexp]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax (exp_pos _).le)
            (mul_nonneg hX (by linarith))
      _ ≤ modeVolumeX .linear (N : ℝ) * (2 * S.Mlo) * (exp (-(1 / 2 - ρ) * S.L1) * (0 + s * S.L1)) :=
          mul_le_mul_of_nonneg_left hdec (mul_nonneg hX (by linarith))
      _ = modeVolumeX .linear (N : ℝ) * (S.v * S.EloS) := by
          rw [hEloD, zero_add, hsL1]; field_simp
      _ ≤ modeVolumeX .linear (N : ℝ) * (sieveVolume N (S.Zs N) * S.EloS) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV hElo0) hX
      _ = _ := by ring
  have hMom : S.Mom (exp (S.Z * Real.log N / 4536)) false S.Klo =
      M false S.Klo ((realPItems (exp (S.Z * L / 4536)) S.Z S.js).map (scale (uw 0))) := rfl
  rw [← hMom] at h
  unfold lowerMain
  linarith

/-! ## The q-bins -/

/-- The GRH error of one bin, bounded at `L1`. -/
theorem bin_errS (hS : S.ValidS) {N : ℕ} (heven : Even N) (C : S.Ctx N) {b : OBin}
    (hb : b ∈ S.bins) (hj1 : 1 ≤ b.j) {n : ℕ}
    (hcard : (n : ℝ) ≤ exp (((b.j : ℝ) + 1) * Real.log N / 1512) * Sbin b.j S.L1) :
    (n : ℝ) * errC N (((b.j : ℝ) + 1) * Real.log N / 1512 + b.R * Real.log N) *
        S.Mom (exp (S.Z * Real.log N / 4536)) true b.K ≤
      modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) * S.EbinS b := by
  have hL42 := hS.L1_ge
  have hX := X_nonneg N
  have hv := v_pos hS.toBase
  have hV := v_le hS.toBase heven C
  have hSb := Sbin_nonneg hj1 (show 0 ≤ S.L1 by linarith)
  have hM0 := Mom_nonneg hS.toBase C true b.K
  have hK0 : (0 : ℤ) ≤ b.K := by have := hS.bin_K b hb; omega
  have hraw := hS.bin_Mp b hb _ C.z_ge (zlo_le hS C) C.zl_ge
  have hMp : 0 ≤ b.Mp := (mul_nonneg_iff_of_pos_left (exp_pos _)).1 (hM0.trans hraw)
  have hM := mom_le hS C hK0 (hS.bin_R b hb) hMp hraw
  set L := Real.log N with hLdef
  have hLL : S.L1 ≤ L := C.L_ge
  have hL0 : 0 ≤ L := by linarith
  set ρ := b.R
  have hr := hS.bin_r b hb
  set lq := ((b.j : ℝ) + 1) * L / 1512
  have hlq0 : 0 ≤ lq := by positivity
  set c := max (3127 / 500 : ℝ) (43 / 80 * (ρ * S.L1)) with hcdef
  have hc : 3127 / 500 ≤ c := le_max_left _ _
  set k := 43 / 80 * (((b.j : ℝ) + 1) / 1512) + 1 / 800
  have hk0 : 0 ≤ k := by positivity
  set s := c / S.L1 + k with hsdef
  have hs0 : 0 < s := by have : 0 < c / S.L1 := div_pos (by linarith) (by linarith); linarith
  have hsL1 : s * S.L1 = c + k * S.L1 := by simp only [s]; field_simp
  set r := 1 / 2 - ((b.j : ℝ) + 1) / 1512 - ρ
  have hmax : max (3127 / 500 : ℝ) (43 / 80 * (ρ * L)) + 43 / 80 * lq + L / 800 ≤ 0 + s * L := by
    have h1 := max_scale (A := 3127 / 500) (B := 43 / 80 * ρ) (by norm_num) (by linarith) hLL
    have e1 : 43 / 80 * (ρ * L) = 43 / 80 * ρ * L := by ring
    have e2 : 43 / 80 * ρ * S.L1 = 43 / 80 * (ρ * S.L1) := by ring
    rw [e1]; rw [e2] at h1
    have e3 : L / S.L1 * c = c / S.L1 * L := by ring
    have e4 : 43 / 80 * lq + L / 800 = k * L := by simp only [k, lq]; ring
    simp only [s]; nlinarith
  have hdec : exp (-r * L) * (0 + s * L) ≤ exp (-r * S.L1) * (0 + s * S.L1) :=
    exp_lin_anti (by nlinarith) (by nlinarith) hLL
  have herr : errC N (lq + ρ * L) ≤ modeVolumeX .linear (N : ℝ) *
      (2 * exp (-Real.log N / 2) * (max (3127 / 500 : ℝ) (43 / 80 * (ρ * L)) + 43 / 80 * lq + L / 800)) := by
    rw [errC_eq C.N_pos]
    apply mul_le_mul_of_nonneg_left _ hX
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 := max_add_le (3127 / 500 : ℝ) (43 / 80 * (ρ * L)) (43 / 80 * lq) (by positivity)
    have h2 : 43 / 80 * (lq + ρ * L) = 43 / 80 * (ρ * L) + 43 / 80 * lq := by ring
    rw [h2]; linarith
  have hexp : exp lq * exp (-Real.log N / 2) * exp (ρ * L) = exp (-r * L) := by
    rw [← exp_add, ← exp_add]; congr 1; simp only [lq, r, L]; ring
  have hEbD : S.EbinS b = 2 * Sbin b.j S.L1 * b.Mp / S.v * (exp (-r * S.L1) * (c + k * S.L1)) := rfl
  have hEb0 : 0 ≤ S.EbinS b := by
    rw [hEbD]
    exact mul_nonneg (div_nonneg (by positivity) hv.le) (mul_nonneg (exp_pos _).le (by nlinarith))
  have hE0 := errC_nonneg N (lq + ρ * L)
  have hA : (n : ℝ) * errC N (lq + ρ * L) * S.Mom (exp (S.Z * L / 4536)) true b.K
      ≤ (exp lq * Sbin b.j S.L1) * (modeVolumeX .linear (N : ℝ) *
          (2 * exp (-Real.log N / 2) * (max (3127 / 500 : ℝ) (43 / 80 * (ρ * L)) + 43 / 80 * lq + L / 800))) *
          (exp (ρ * L) * b.Mp) :=
    mul_le_mul (mul_le_mul hcard herr hE0 (by positivity)) hM hM0 (by positivity)
  have hq : 0 ≤ max (3127 / 500 : ℝ) (43 / 80 * (ρ * L)) + 43 / 80 * lq + L / 800 := by
    have := le_max_left (3127 / 500 : ℝ) (43 / 80 * (ρ * L)); positivity
  calc (n : ℝ) * errC N (lq + ρ * L) * S.Mom (exp (S.Z * L / 4536)) true b.K
      ≤ _ := hA
    _ = modeVolumeX .linear (N : ℝ) * (2 * Sbin b.j S.L1 * b.Mp) *
          ((exp lq * exp (-Real.log N / 2) * exp (ρ * L)) *
            (max (3127 / 500 : ℝ) (43 / 80 * (ρ * L)) + 43 / 80 * lq + L / 800)) := by ring
    _ ≤ modeVolumeX .linear (N : ℝ) * (2 * Sbin b.j S.L1 * b.Mp) * (exp (-r * L) * (0 + s * L)) := by
        rw [hexp]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax (exp_pos _).le)
          (mul_nonneg hX (by positivity))
    _ ≤ modeVolumeX .linear (N : ℝ) * (2 * Sbin b.j S.L1 * b.Mp) * (exp (-r * S.L1) * (0 + s * S.L1)) :=
        mul_le_mul_of_nonneg_left hdec (mul_nonneg hX (by positivity))
    _ = modeVolumeX .linear (N : ℝ) * (S.v * S.EbinS b) := by
        rw [hEbD, zero_add, hsL1]; field_simp
    _ ≤ modeVolumeX .linear (N : ℝ) * (sieveVolume N (S.Zs N) * S.EbinS b) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV hEb0) hX
    _ = _ := by ring

theorem bin_partS (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (hL : LabelPremise) (hS : S.ValidS) {N : ℕ} (heven : Even N) (C : S.Ctx N) {Y : ℝ}
    {b : OBin} (hb : b ∈ S.bins) (hjb : S.jlo ≤ b.j) :
    ∑ q ∈ (mediumPrimesReal N (S.Zs N) Y).filter (fun q => idx (Real.log N) q = b.j),
        sievedVonMangoldtDvd .linear N (S.Zs N) q ≤
      modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) * (S.Hb b.j * (1 + b.Tp) + S.EbinS b) := by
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
  have hRN : lq + b.R * L ≤ Real.log N := by
    have := hS.bin_r b hb
    have h1 : 0 ≤ 1 / 2 - ((b.j : ℝ) + 1) / 1512 - b.R := by
      by_contra h; push Not at h
      have : (1 / 2 - ((b.j : ℝ) + 1) / 1512 - b.R) * S.L1 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h.le (by linarith)
      linarith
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
  have SH := segHypS hS C (hS.bin_K b hb) (hS.bin_R b hb)
  have h := ord_upper_sum_real hGRH hL SH heven C.Zs (hL42.trans C.L_ge)
    (hS.bin_Tp b hb _ C.z_ge C.zl_ge) B hQ hRN
  -- main term
  have htot : ∑ q ∈ B, 1 / (Nat.totient q : ℝ) = ∑ q ∈ B, 1 / ((q : ℝ) - 1) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Nat.totient_prime (hQ q hq).1, Nat.cast_sub (hQ q hq).1.one_le, Nat.cast_one]
  have hrec := bin_recip_le hGRH hj1 hja C.L_ge B hInB
  rw [htot] at h
  have hTp0 : 0 ≤ 1 + b.Tp := by
    have := (Tab_nonneg hS.toBase C true b.K.toNat).trans (hS.bin_Tp b hb _ C.z_ge C.zl_ge)
    linarith
  have hX := X_nonneg N
  have hv := v_pos hS.toBase
  have hV := v_le hS.toBase heven C
  have hV0 : 0 ≤ sieveVolume N (S.Zs N) := hv.le.trans hV
  have hmain : (∑ q ∈ B, 1 / ((q : ℝ) - 1)) * modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) *
      (1 + b.Tp) ≤ modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) * (S.Hb b.j * (1 + b.Tp)) := by
    have := mul_le_mul_of_nonneg_right hrec (mul_nonneg (mul_nonneg hX hV0) hTp0)
    unfold Hb
    nlinarith
  -- error term
  have hcard := bin_card_le hGRH hj1 hja C.L_ge B hInB
  have herrT : (B.card : ℝ) * errC N (lq + b.R * L) * S.Mom (exp (S.Z * Real.log N / 4536)) true b.K ≤
      modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) * S.EbinS b :=
    bin_errS hS heven C hb hj1 hcard
  have hMom : S.Mom (exp (S.Z * Real.log N / 4536)) true b.K =
      M true b.K ((realPItems (exp (S.Z * Real.log N / 4536)) S.Z S.js).map (scale (uw 0))) := rfl
  rw [← hMom] at h
  linarith

/-! ## Assembly -/

theorem medium_splitS (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (hL : LabelPremise) (hS : S.ValidS) {N : ℕ} (heven : Even N) (C : S.Ctx N) {Y : ℝ}
    (hY : Y ≤ exp (S.Yc * Real.log N / 1512)) :
    ∑ q ∈ mediumPrimesReal N (S.Zs N) Y,
        ∑ p ∈ (sievedPrimesReal N (S.Zs N)).filter (fun p => q ∣ N - p),
          primeShiftWeight .linear N p ≤
      modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) *
        ((S.bins.map fun b => S.Hb b.j * (1 + b.Tp)).sum + (S.bins.map S.EbinS).sum) := by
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
        (S.Hb b.j * (1 + b.Tp) + S.EbinS b)).sum := by
    apply List.sum_le_sum
    intro b hb
    have hjb : S.jlo ≤ b.j := ((mem_bins_j hS.toBase).1 (List.mem_map_of_mem hb)).1
    exact bin_partS hGRH hL hS heven C hb hjb
  rw [List.sum_map_mul_left, List.sum_map_add] at h3
  linarith

/-- **The ordinary side of a segment**, scale-covariant form. -/
theorem ord_segment_boundS (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (hL : LabelPremise) (hP : T0Premise) (S : OrdSeg) (hS : S.ValidS) {N : ℕ} (heven : Even N)
    (hN1 : S.L1 ≤ Real.log N) (hN2 : Real.log N ≤ S.Λ * S.L1) {Y : ℝ}
    (hY : Y ≤ exp (S.Yc * Real.log N / 1512)) :
    modeVolumeX .linear (N : ℝ) * sieveVolume N (S.Zs N) *
        (S.lowerMain - S.halfMain - S.sqT - S.endT - S.errOrdS) ≤
      ordinaryScore .linear N (S.Zs N) Y := by
  have C := ctx hP hS.toBase hN1 hN2
  have hlow := lower_partS hGRH hL hS heven C
  have hmed := medium_splitS hGRH hL hS heven C hY
  have hsq := square_part hS.toBase heven C
  have hvm := vonMangoldt_sub_sievedPrimes_le .linear (show 2 ≤ N by have := C.N4; omega)
    (Z := S.Zs N)
  have hend := endpoint_discrepancy_le .linear (N := N) hS.L1_ge hN1 (v_pos hS.toBase) (v_le hS.toBase heven C)
  simp only [show modeWeightMax .linear = 1 from rfl, show modeNormConst .linear = 2 from rfl]
    at hvm hend
  have hL0 : 0 ≤ Real.log N := by linarith [hS.L1_ge]
  have hsq0 : 0 ≤ Real.sqrt N * Real.log N := mul_nonneg (Real.sqrt_nonneg _) hL0
  have hendT : S.endT = 3 * 1 * 2 * S.L1 / S.v * exp (-S.L1 / 2) := by unfold endT; ring
  have hE : S.errOrdS = S.EloS + 1 / 2 * (S.bins.map S.EbinS).sum := rfl
  have hH : S.halfMain = 1 / 2 * (S.bins.map fun b => S.Hb b.j * (1 + b.Tp)).sum := rfl
  rw [hE, hH, hendT]
  unfold ordinaryScore
  linarith
end OrdSeg

end ChenRay.Errors
