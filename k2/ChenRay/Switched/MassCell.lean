import ChenRay.Switched.MassS
import ChenRay.Switched.WinHarm

/-!
# Cell decomposition of the windowed prime-triple mass (premise `hmass`)

The `q`- and `r`-ranges of a window are covered by cells `c = (c₁, c₂)` (`e^{c₁} < q ≤ e^{c₂}`). For
`L = log N`:

`cellG L w c d = max 0 (G(s') - e^{2tp + 2(c₁+d₁) - 2L} Plow⁺ tp)`, and `0` when
`c₁ + d₁ ≥ Δ + L - tp` (the `s`-range is then empty),
`s' = min(c₂ + d₂, Δ + L - tp)`, `G = Gfun L th`.

`window_mass_le`: `Σ_{q,r,s} τ(s) K(qrs/N) ≤ N · Σ_{c,d} winH(c)·winH(d)·cellG L w c d`.
`mass_le`: `log N · coarseWindowMass N wins ≤ (N/2) · massL wins (log N)`, which discharges `hmass`
whenever `massL wins (log N) ≤ massTot`.
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs Finset
open scoped Classical

noncomputable def cellG (L : ℝ) (w : CoarseWindowU) (c d : ℝ × ℝ) : ℝ :=
  if 1 / 1000 + L - wTp w ≤ c.1 + d.1 then 0 else
  max 0 (Gfun L (wTh w) (min (c.2 + d.2) (1 / 1000 + L - wTp w)) -
    Real.exp (2 * wTp w + 2 * (c.1 + d.1) - 2 * L) * max 0 (Plow (wTp w)))

lemma cellG_nonneg (L : ℝ) (w : CoarseWindowU) (c d : ℝ × ℝ) : 0 ≤ cellG L w c d := by
  unfold cellG; split_ifs
  · exact le_rfl
  · exact le_max_left _ _

/-- `q` lies in cell `c`. -/
def InCell (c : ℝ × ℝ) (q : ℕ) : Prop := Real.exp c.1 < (q : ℝ) ∧ (q : ℝ) ≤ Real.exp c.2

theorem pair_le (hU : PSumUp) (hL : PSumLow) {N : ℕ} (hN : 0 < N) (w : CoarseWindowU)
    (htp : 60 ≤ wTp w) {c d : ℝ × ℝ} {q r : ℕ} (hq : InCell c q) (hr : InCell d r) :
    ∑ s ∈ coarseWinS N w, coarseWinWS w s *
        (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re ≤
      ((N : ℝ) / ((q : ℝ) * r)) * cellG (Real.log N) w c d := by
  have hqR : (0 : ℝ) < q := lt_trans (Real.exp_pos _) hq.1
  have hrR : (0 : ℝ) < r := lt_trans (Real.exp_pos _) hr.1
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hq0 : 0 < q := by exact_mod_cast hqR
  have hr0 : 0 < r := by exact_mod_cast hrR
  refine (s_sum_le hN w hq0 hr0).trans ?_
  set L := Real.log (N : ℝ)
  set ℓ := Real.log q + Real.log r
  set tp := wTp w
  set th := wTh w
  set t := min th (1 / 1000 + Real.log N - Real.log q - Real.log r)
  have hcoef : 0 ≤ (N : ℝ) / ((q : ℝ) * r) := by positivity
  have hpre : 0 ≤ (q : ℝ) * r / N := by positivity
  by_cases htt : tp ≤ t
  · -- the `s`-range is nonempty
    have hth_tp : tp ≤ th := htt.trans (min_le_left _ _)
    have hPU := hU t (by linarith)
    have hPL := hL tp htp
    have hP0 : 0 ≤ psum (Real.exp tp) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hPL' : Real.exp (2 * tp) * max 0 (Plow tp) ≤ psum (Real.exp tp) := by
      rcases le_total (Plow tp) 0 with h | h
      · rw [max_eq_left h]; simpa using hP0
      · rw [max_eq_right h]; exact hPL
    rw [primeIocSum_eq htt]
    -- `(qr/N) e^{2x} = (N/(qr)) e^{2x + 2ℓ - 2L}`
    have hid : ∀ x : ℝ, (q : ℝ) * r / N * Real.exp (2 * x) =
        (N : ℝ) / ((q : ℝ) * r) * Real.exp (2 * x + 2 * ℓ - 2 * L) := by
      intro x
      have e1 : Real.exp (2 * x + 2 * ℓ - 2 * L) =
          Real.exp (2 * x) * ((q : ℝ) * r) ^ 2 / (N : ℝ) ^ 2 := by
        rw [Real.exp_sub, Real.exp_add]
        have : Real.exp (2 * ℓ) = ((q : ℝ) * r) ^ 2 := by
          rw [show 2 * ℓ = 2 * Real.log ((q : ℝ) * r) by rw [Real.log_mul hqR.ne' hrR.ne'],
            ← Real.log_rpow (by positivity), Real.exp_log (by positivity)]; norm_cast
        have h2 : Real.exp (2 * L) = (N : ℝ) ^ 2 := by
          rw [← Real.log_rpow hNR, Real.exp_log (by positivity)]; norm_cast
        rw [this, h2]
      rw [e1]; field_simp
    have hℓ : ℓ ≤ min (c.2 + d.2) (1 / 1000 + L - tp) := by
      refine le_min ?_ ?_
      · have h1 : Real.log q ≤ c.2 := (Real.log_le_iff_le_exp hqR).mpr hq.2
        have h2 : Real.log r ≤ d.2 := (Real.log_le_iff_le_exp hrR).mpr hr.2
        simp only [ℓ]; linarith
      · have := htt.trans (min_le_right _ _); simp only [ℓ, L]; linarith
    have hs8 : 8 ≤ min th (1 / 1000 + L - min (c.2 + d.2) (1 / 1000 + L - tp)) :=
      le_min (by linarith) (by linarith [min_le_right (c.2 + d.2) (1 / 1000 + L - tp)])
    have hG := Gfun_mono (L := L) (th := th) hℓ hs8
    have hGt : Gfun L th ℓ = Real.exp (2 * t + 2 * ℓ - 2 * L) * Pup t := by
      unfold Gfun; congr 3 <;> simp only [t, L, ℓ] <;> ring_nf
    have hlo : Real.exp (2 * tp + 2 * (c.1 + d.1) - 2 * L) * max 0 (Plow tp) ≤
        Real.exp (2 * tp + 2 * ℓ - 2 * L) * max 0 (Plow tp) := by
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (le_max_left _ _)
      have h1 : c.1 < Real.log q := (Real.lt_log_iff_exp_lt hqR).mpr hq.1
      have h2 : d.1 < Real.log r := (Real.lt_log_iff_exp_lt hrR).mpr hr.1
      simp only [ℓ]; linarith
    calc (q : ℝ) * r / N * (psum (Real.exp t) - psum (Real.exp tp))
        ≤ (q : ℝ) * r / N * (Real.exp (2 * t) * Pup t - Real.exp (2 * tp) * max 0 (Plow tp)) :=
          mul_le_mul_of_nonneg_left (by linarith) hpre
      _ = (N : ℝ) / ((q : ℝ) * r) * (Real.exp (2 * t + 2 * ℓ - 2 * L) * Pup t -
            Real.exp (2 * tp + 2 * ℓ - 2 * L) * max 0 (Plow tp)) := by
          rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, hid, hid]; ring
      _ ≤ (N : ℝ) / ((q : ℝ) * r) * cellG L w c d := by
          refine mul_le_mul_of_nonneg_left ?_ hcoef
          have hkeep : ¬ (1 / 1000 + L - tp ≤ c.1 + d.1) := by
            have h1 : c.1 < Real.log q := (Real.lt_log_iff_exp_lt hqR).mpr hq.1
            have h2 : d.1 < Real.log r := (Real.lt_log_iff_exp_lt hrR).mpr hr.1
            have := htt.trans (min_le_right _ _); simp only [L] at *; linarith
          unfold cellG
          split_ifs with hk
          · exact absurd hk hkeep
          refine le_trans ?_ (le_max_right _ _)
          rw [← hGt]; linarith
  · rw [primeIocSum_eq_zero (not_le.mp htt).le, mul_zero]
    exact mul_nonneg hcoef (cellG_nonneg _ _ _ _)

end ChenRay.Switched
