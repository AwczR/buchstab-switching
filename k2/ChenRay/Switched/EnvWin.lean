import ChenRay.Switched.Env
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvSoundGAlpha

/-!
# `hEnv` for a coarse window (`α = 7/10`, uniform zero bins)

`win_hEnv` discharges the `hEnv` premise of `win_np_toSieve` / `switched_segment_fam` for a window
with `log`-lower ramp edge `sLoU/10⁵ - 1/100 ≥ 16`, with

* `cE = max 0 (A·G₀.₇ + B + Ext)`, `sE = fE = max 0 A`
  (`A = envA`, `B = envB`, `Ext = envExt` of `Env.lean`, bins `(r, ℓ, nb)` free),
* `G₀.₇ = 7.321177324987859630 ≥ clampedGAlpha (7/10)` (k2's `clampedGAlphaHi18_sound`,
  evaluated by the kernel).
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs
open Complex

set_option maxRecDepth 100000 in
theorem gAlphaHi_07 : clampedGAlphaHi18 ⟨7, 10⟩ = 7321177324987859630 := by decide +kernel

/-- `G₀.₇`. -/
noncomputable def G07 : ℝ := 7321177324987859630 / 1000000000000000000

theorem clampedGAlpha_07_le : clampedGAlpha (7 / 10) ≤ G07 := by
  have h := SwAuditChunks.clampedGAlphaHi18_sound (α := ⟨7, 10⟩) (by unfold RatQ.WF; norm_num)
    (by unfold RatQ.val; norm_num) (by unfold RatQ.val; norm_num)
  have hv : (⟨7, 10⟩ : RatQ).val = 7 / 10 := by unfold RatQ.val; norm_num
  rw [hv, gAlphaHi_07] at h
  unfold G07
  have hS : (SW18 : ℝ) = 1000000000000000000 := by unfold SW18; norm_num
  rw [hS] at h
  have hc : ((7321177324987859630 : ℤ) : ℝ) = 7321177324987859630 := by norm_num
  rw [hc] at h; exact h

noncomputable def envS (w : CoarseWindowU) (r ℓ : ℝ) (nb : ℕ) : ℝ :=
  max 0 (envA ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (7 / 10) r ℓ nb)

noncomputable def envC (w : CoarseWindowU) (bCell r ℓ : ℝ) (nb : ℕ) : ℝ :=
  max 0 (envA ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (7 / 10) r ℓ nb * G07 +
    envB ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (7 / 10) r ℓ nb +
    envExt ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) bCell)

theorem win_hEnv (hGRH : CitedPremises.UpstreamGRHPremise) {N : ℕ} (hN_pos : 0 < N)
    {bCell : ℝ} (hlogN : Real.log (N : ℝ) ≤ bCell) (w : CoarseWindowU)
    (hs : 1601000 ≤ w.sLoU) (hsab : w.sLoU ≤ w.sHiU)
    {r ℓ : ℝ} {nb : ℕ} (hr : 0 ≤ r) (hℓ : 0 < ℓ) (hE : 1 ≤ r + (nb - 1) * ℓ) :
    ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → ψ ≠ 1 → ∀ t : ℝ,
      ‖trapezoidPrimeSum ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (1 / 100) N ψ t‖ ≤
        envC w bCell r ℓ nb + envS w r ℓ nb * Real.log (f : ℝ) +
          envS w r ℓ nb * Real.log (4 + |t|) := by
  intro f _ ψ hprim hψ t
  have ha : (16 : ℝ) ≤ (w.sLoU : ℝ) / 100000 - 1 / 100 := by
    have : (1601000 : ℝ) ≤ (w.sLoU : ℝ) := by exact_mod_cast hs
    linarith [show (w.sLoU : ℝ) / 100000 = (w.sLoU : ℝ) * (1 / 100000) by ring]
  have hab : (w.sLoU : ℝ) / 100000 ≤ (w.sHiU : ℝ) / 100000 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hsab) (by norm_num)
  have h := env_bound hGRH (by norm_num : (0 : ℝ) < 1 / 100) (by linarith) hab ha hN_pos hlogN
    (α := 7 / 10) (by norm_num) (by norm_num) hr hℓ hE clampedGAlpha_07_le ψ hprim hψ t
  have hlf : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  have hlt : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have h1 := mul_le_mul_of_nonneg_right
    (le_max_right 0 (envA ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (7 / 10) r ℓ nb)) hlf
  have h2 := mul_le_mul_of_nonneg_right
    (le_max_right 0 (envA ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (7 / 10) r ℓ nb)) hlt
  have h3 := le_max_right 0
    (envA ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (7 / 10) r ℓ nb * G07 +
      envB ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (7 / 10) r ℓ nb +
      envExt ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) bCell)
  unfold envC envS
  linarith

lemma envS_nonneg (w : CoarseWindowU) (r ℓ : ℝ) (nb : ℕ) : 0 ≤ envS w r ℓ nb := le_max_left _ _
lemma envC_nonneg (w : CoarseWindowU) (b r ℓ : ℝ) (nb : ℕ) : 0 ≤ envC w b r ℓ nb := le_max_left _ _

lemma famWindows_s_le {pairs : List (ℕ × ℕ)} {yU bU : ℕ}
    (hpb : ∀ pr ∈ pairs, pr.1 + 2 * yU ≤ bU) :
    ∀ w ∈ famWindows pairs yU bU, w.sLoU ≤ w.sHiU := by
  intro w hw
  have hmed : ∀ w ∈ pairs.flatMap (fun (x : ℕ × ℕ) =>
      [(⟨4, x.1, x.2, yU, (bU - x.1) / 2, yU, (bU - x.1) / 2⟩ : CoarseWindowU),
       ⟨2, x.1, x.2, yU, (bU - x.1) / 2, (bU - x.1) / 2, bU - x.1 - yU⟩]), w.sLoU ≤ w.sHiU := by
    intro w hw
    obtain ⟨pr, hpr, hw'⟩ := List.mem_flatMap.1 hw
    have h2 := hpb pr hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl <;> simp only <;> omega
  unfold famWindows at hw
  simp only at hw
  split_ifs at hw with h3
  · rcases List.mem_append.1 hw with h | h
    · exact hmed w h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp only <;> omega
  · exact hmed w hw

/-- `hEnv` (with `hcsf`) of `switched_segment_fam` for every family window; bins per window. -/
theorem famWindows_env (hGRH : CitedPremises.UpstreamGRHPremise) {N : ℕ} (hN_pos : 0 < N)
    {bCell : ℝ} (hlogN : Real.log (N : ℝ) ≤ bCell)
    {pairs : List (ℕ × ℕ)} {yU bU : ℕ} (hy : 1601000 ≤ yU)
    (hpb : ∀ pr ∈ pairs, pr.1 + 2 * yU ≤ bU)
    (rS ℓS : CoarseWindowU → ℝ) (nbS : CoarseWindowU → ℕ)
    (hbins : ∀ w ∈ famWindows pairs yU bU, 0 ≤ rS w ∧ 0 < ℓS w ∧ 1 ≤ rS w + (nbS w - 1) * ℓS w) :
    ∀ w ∈ famWindows pairs yU bU,
      (0 ≤ envC w bCell (rS w) (ℓS w) (nbS w) ∧ 0 ≤ envS w (rS w) (ℓS w) (nbS w)) ∧
      ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → ψ ≠ 1 → ∀ t : ℝ,
        ‖trapezoidPrimeSum ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (1 / 100) N ψ t‖ ≤
          envC w bCell (rS w) (ℓS w) (nbS w) + envS w (rS w) (ℓS w) (nbS w) * Real.log (f : ℝ) +
            envS w (rS w) (ℓS w) (nbS w) * Real.log (4 + |t|) := by
  intro w hw
  obtain ⟨h1, h2, h3⟩ := hbins w hw
  refine ⟨⟨envC_nonneg _ _ _ _ _, envS_nonneg _ _ _ _⟩, ?_⟩
  exact win_hEnv hGRH hN_pos hlogN w (hy.trans (famWindows_props hpb w hw).2.2)
    (famWindows_s_le hpb w hw) h1 h2 h3

end ChenRay.Switched
