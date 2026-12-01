import ChenRay.Switched.Principal
import BuchstabSwitchingK2.FiniteSlabs.CoarseSwitchedMass

/-!
# The switched triple sum over prime windows (k2 kernel)

The switched sum is majorised by the endpoint fee plus `log N` times the windowed total weight
`coarseWindowTotalWeight` (k2, `CoarseSwitchedMass`), for any list of windows that covers the
one-medium triples with weight `1/2` and the zero-medium ones with weight `1` (`WinCover`, a
purely combinatorial condition on the windows). The kernel is k2's `logSmoothLinearKernelC (1/1000)`,
the `s`-ramps are k2's trapezoids of width `1/100`. The proof follows k2's
`coarse_windows_cover_switchedTripleSum` with its cell certificate replaced by real parameters
and its family-specific cover by `WinCover`.

Public: `winHit`, `WinCover`, `switched_le_windows`.
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2.FiniteSlabs Finset
open scoped Classical

/-- Ramp-weighted number of representations `n = q r s` in the window `w`. -/
noncomputable def winHit (N : ℕ) (w : CoarseWindowU) (n : ℕ) : ℝ :=
  ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
    if q * r * s = n then coarseWinWS w s else 0

/-- The windows cover every one-medium `N - p` with weight `1/2` and every zero-medium one with
weight `1`, for the sieved primes `p > zs`. -/
def WinCover (N : ℕ) (Z Y zs : ℝ) (wins : List CoarseWindowU) : Prop :=
  ∀ p ∈ sievedPrimesReal N Z, zs < (p : ℝ) →
    (oneMediumTriple Z Y (N - p) →
      (1 / 2 : ℝ) ≤ (wins.map fun w => (1 / (w.facDen : ℝ)) * winHit N w (N - p)).sum) ∧
    (zeroMediumTriple Y (N - p) →
      (1 : ℝ) ≤ (wins.map fun w => (1 / (w.facDen : ℝ)) * winHit N w (N - p)).sum)

set_option maxHeartbeats 1200000 in
/-- The switched triple sum is at most the endpoint fee plus `log N` times the windowed weight. -/
theorem switched_le_windows {N : ℕ} (hN_pos : 0 < N) {Z Zv Y logZs a b v : ℝ}
    (hlo : a ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ b)
    (hv_pos : 0 < v) (hvol_le : v ≤ sieveVolume N Zv)
    {S_sw : FinDivSieve N} (hS_ev : UpperFor N (Real.exp logZs) S_sw)
    (wins : List CoarseWindowU)
    (hcov : WinCover N Z Y (Real.exp logZs) wins) :
    switchedTripleSum .linear N Z Y ≤
      ((2 * b / v) * Real.exp (logZs - a)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Zv) +
      Real.log (N : ℝ) * coarseWindowTotalWeight N wins S_sw := by
  set Zc := Real.exp logZs
  set Δ : ℝ := 1 / 1000
  have hΔ_pos : (0 : ℝ) < Δ := by dsimp [Δ]; norm_num
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hvol_pos : 0 < sieveVolume N Zv := lt_of_lt_of_le hv_pos hvol_le
  have hXV_pos : 0 < modeVolumeX .linear (N : ℝ) * sieveVolume N Zv := by
    unfold modeVolumeX modeNormConst; positivity
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN_pos)
  have hb_nn : 0 ≤ b := hlogN_nn.trans hhi
  -- Helper: `oneMediumTriple` and `zeroMediumTriple` are disjoint!
  have hdisj_med : ∀ n, oneMediumTriple Z Y n → ¬ zeroMediumTriple Y n := by
    intro n ⟨q1, r1, s1, hq1, _, _, _, hq1Y, _, _, hn1⟩ ⟨q2, r2, s2, hq2, hr2, hs2, hq2Y, hqr2, hrs2, hn2⟩
    have hdvd : q1 ∣ q2 * r2 * s2 := by rw [← hn2, hn1]; exact dvd_mul_of_dvd_left (dvd_mul_right q1 r1) s1
    rcases (hq1.dvd_mul.mp hdvd) with h12 | h3
    · rcases (hq1.dvd_mul.mp h12) with h1 | h2
      · have heq : (q1 : ℝ) = (q2 : ℝ) := by exact_mod_cast (Nat.prime_dvd_prime_iff_eq hq1 hq2).mp h1
        linarith
      · have heq : (q1 : ℝ) = (r2 : ℝ) := by exact_mod_cast (Nat.prime_dvd_prime_iff_eq hq1 hr2).mp h2
        have hlt : (q2 : ℝ) < (r2 : ℝ) := by exact_mod_cast hqr2
        linarith
    · have heq : (q1 : ℝ) = (s2 : ℝ) := by exact_mod_cast (Nat.prime_dvd_prime_iff_eq hq1 hs2).mp h3
      have hlt : (q2 : ℝ) < (s2 : ℝ) := by exact_mod_cast (lt_trans hqr2 hrs2)
      linarith
  -- Helper: `S_sw.eval m ≥ 0` for all `m`
  have hS_nn : ∀ m : ℕ, 0 ≤ S_sw.eval m := fun m => by
    have h := hS_ev m
    have h0 : (0 : ℝ) ≤ (if ∀ p ∈ allOddSievePrimes N Zc, ¬ p ∣ m then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    exact h0.trans h
  -- Helper: kernel nonnegative
  have hkern_nn : ∀ u : ℝ, 0 ≤ (logSmoothLinearKernelC Δ u).re := fun x => by
    unfold logSmoothLinearKernelC
    split_ifs with h1 h2 h3
    · exact h1.le
    · rw [Complex.ofReal_re]
      have hl : Real.log x ≤ Δ := by have := Real.log_le_log h1 h3; rwa [Real.log_exp] at this
      exact mul_nonneg h1.le (sub_nonneg.mpr ((div_le_one hΔ_pos).mpr hl))
    · simp
    · simp
  -- Split `switchedTripleSum` into `p ≤ ⌊Zc⌋` and `⌊Zc⌋ < p`!
  set S1 := (sievedPrimesReal N Z).filter (fun p => oneMediumTriple Z Y (N - p))
  set S0 := (sievedPrimesReal N Z).filter (fun p => zeroMediumTriple Y (N - p))
  have hS1_split : ∑ p ∈ S1, primeShiftWeight .linear N p =
      (∑ p ∈ S1.filter (fun p => p ≤ Nat.floor Zc), primeShiftWeight .linear N p) +
      (∑ p ∈ S1.filter (fun p => ¬ p ≤ Nat.floor Zc), primeShiftWeight .linear N p) :=
    (Finset.sum_filter_add_sum_filter_not S1 (fun p => p ≤ Nat.floor Zc) _).symm
  have hS0_split : ∑ p ∈ S0, primeShiftWeight .linear N p =
      (∑ p ∈ S0.filter (fun p => p ≤ Nat.floor Zc), primeShiftWeight .linear N p) +
      (∑ p ∈ S0.filter (fun p => ¬ p ≤ Nat.floor Zc), primeShiftWeight .linear N p) :=
    (Finset.sum_filter_add_sum_filter_not S0 (fun p => p ≤ Nat.floor Zc) _).symm
  -- Part 1 (`p ≤ ⌊Zc⌋`): the endpoint fee.
  have hsmall_bd :
      (1 / 2 : ℝ) * (∑ p ∈ S1.filter (fun p => p ≤ Nat.floor Zc), primeShiftWeight .linear N p) +
      (∑ p ∈ S0.filter (fun p => p ≤ Nat.floor Zc), primeShiftWeight .linear N p) ≤
      ((2 * b / v) * Real.exp (logZs - a)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Zv) := by
    have hdisj_sm : Disjoint (S1.filter (fun p => p ≤ Nat.floor Zc)) (S0.filter (fun p => p ≤ Nat.floor Zc)) := by
      rw [Finset.disjoint_left]; intro p h1 h0
      exact hdisj_med (N - p) (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp h0).1).2
    have hsub_sm : S1.filter (fun p => p ≤ Nat.floor Zc) ∪ S0.filter (fun p => p ≤ Nat.floor Zc) ⊆
        Finset.Icc 1 (Nat.floor Zc) := fun p hp => by
      simp only [Finset.mem_union, Finset.mem_filter, S1, S0, sievedPrimesReal, Finset.mem_Icc] at hp ⊢
      rcases hp with ⟨⟨⟨_, hp_pr, _, _⟩, _⟩, hle⟩ | ⟨⟨⟨_, hp_pr, _, _⟩, _⟩, hle⟩ <;> exact ⟨hp_pr.one_le, hle⟩
    have hpw_le : ∀ p ∈ S1.filter (fun p => p ≤ Nat.floor Zc) ∪ S0.filter (fun p => p ≤ Nat.floor Zc),
        primeShiftWeight .linear N p ≤ b := fun p hp => by
      have hpN : p < N ∧ p.Prime := by
        simp only [Finset.mem_union, Finset.mem_filter, S1, S0, sievedPrimesReal, Finset.mem_range] at hp
        rcases hp with ⟨⟨⟨h1, h2, _, _⟩, _⟩, _⟩ | ⟨⟨⟨h1, h2, _, _⟩, _⟩, _⟩ <;> exact ⟨h1, h2⟩
      unfold primeShiftWeight modeWeight; dsimp only
      have hdiv_nn : 0 ≤ (p : ℝ) / (N : ℝ) := by positivity
      have hlogp_le : Real.log (p : ℝ) ≤ b :=
        (Real.log_le_log (Nat.cast_pos.mpr hpN.2.pos) (Nat.cast_le.mpr hpN.1.le)).trans hhi
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpN.2.one_le)
      calc Real.log (p : ℝ) * (1 - (p : ℝ) / (N : ℝ))
          ≤ Real.log (p : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith) hlogp_nn
        _ ≤ b := by linarith
    have hpw_nn : ∀ p ∈ S1.filter (fun p => p ≤ Nat.floor Zc), 0 ≤ primeShiftWeight .linear N p := fun p hp => by
      have hpN : p < N ∧ p.Prime := by
        simp only [Finset.mem_filter, S1, sievedPrimesReal, Finset.mem_range] at hp; exact ⟨hp.1.1.1, hp.1.1.2.1⟩
      unfold primeShiftWeight modeWeight; dsimp only
      exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hpN.2.one_le))
        (sub_nonneg.mpr ((div_le_one hNR).mpr (Nat.cast_le.mpr hpN.1.le)))
    have hhalf_le : (1 / 2 : ℝ) * (∑ p ∈ S1.filter (fun p => p ≤ Nat.floor Zc), primeShiftWeight .linear N p) ≤
        ∑ p ∈ S1.filter (fun p => p ≤ Nat.floor Zc), primeShiftWeight .linear N p := by
      have hnn := Finset.sum_nonneg hpw_nn; linarith
    have hsum_le_Zc :
        (∑ p ∈ S1.filter (fun p => p ≤ Nat.floor Zc), primeShiftWeight .linear N p) +
        (∑ p ∈ S0.filter (fun p => p ≤ Nat.floor Zc), primeShiftWeight .linear N p) ≤ Zc * b := by
      rw [← Finset.sum_union hdisj_sm]
      calc _ ≤ ∑ _p ∈ S1.filter (fun p => p ≤ Nat.floor Zc) ∪ S0.filter (fun p => p ≤ Nat.floor Zc), b :=
            Finset.sum_le_sum hpw_le
        _ ≤ ∑ _p ∈ Finset.Icc 1 (Nat.floor Zc), b :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_sm fun _ _ _ => hb_nn
        _ = ((Nat.floor Zc : ℕ) : ℝ) * b := by simp
        _ ≤ Zc * b := mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le) hb_nn
    have hN_ge_ea : Real.exp a ≤ (N : ℝ) := (Real.le_log_iff_exp_le hNR).mp hlo
    have hZc_le : Zc * b ≤
        ((2 * b / v) * Real.exp (logZs - a)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Zv) := by
      unfold modeVolumeX modeNormConst
      have h1 : Zc * b = (2 * b * Real.exp (logZs - a)) * (Real.exp a / 2) := by
        dsimp [Zc]; rw [Real.exp_sub]; field_simp [(Real.exp_pos a).ne']
      rw [h1]
      have h2 : Real.exp a / 2 ≤ (N : ℝ) / 2 := by linarith
      have h3 : (1 : ℝ) ≤ sieveVolume N Zv / v := (one_le_div hv_pos).mpr hvol_le
      calc (2 * b * Real.exp (logZs - a)) * (Real.exp a / 2)
          ≤ (2 * b * Real.exp (logZs - a)) * ((N : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ (2 * b * Real.exp (logZs - a)) * ((N : ℝ) / 2) * (sieveVolume N Zv / v) :=
            le_mul_of_one_le_right (by positivity) h3
        _ = (2 * b / v * Real.exp (logZs - a)) * ((N : ℝ) / 2 * sieveVolume N Zv) := by
            field_simp
    have hfin1 := add_le_add_right hhalf_le (∑ p ∈ S0.filter (fun p => p ≤ Nat.floor Zc), primeShiftWeight .linear N p)
    linarith only [hfin1, hsum_le_Zc, hZc_le]
  -- Part 2 (`p > ⌊Zc⌋`): the windows cover the triples.
  have hhit_nn : ∀ w n, 0 ≤ winHit N w n := fun w n =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl
  have hZc_lt : ∀ p : ℕ, ¬ p ≤ Nat.floor Zc → Zc < (p : ℝ) := fun p hp =>
    (Nat.lt_floor_add_one Zc).trans_le (by exact_mod_cast (by omega : Nat.floor Zc + 1 ≤ p))
  have hcover_one : ∀ p ∈ S1.filter (fun p => ¬ p ≤ Nat.floor Zc),
      (1 / 2 : ℝ) ≤ (wins.map fun w => (1 / (w.facDen : ℝ)) * winHit N w (N - p)).sum := fun p hp => by
    have h := Finset.mem_filter.mp hp
    exact (hcov p (Finset.mem_filter.mp h.1).1 (hZc_lt p h.2)).1 (Finset.mem_filter.mp h.1).2
  have hcover_zero : ∀ p ∈ S0.filter (fun p => ¬ p ≤ Nat.floor Zc),
      (1 : ℝ) ≤ (wins.map fun w => (1 / (w.facDen : ℝ)) * winHit N w (N - p)).sum := fun p hp => by
    have h := Finset.mem_filter.mp hp
    exact (hcov p (Finset.mem_filter.mp h.1).1 (hZc_lt p h.2)).2 (Finset.mem_filter.mp h.1).2
  -- Now sum over `p ∈ (S1 ∪ S0).filter (¬ p ≤ ⌊Zc⌋)` and swap `∑ p` inside `∑ q, ∑ r, ∑ s`!
  set S_gt := S1.filter (fun p => ¬ p ≤ Nat.floor Zc) ∪ S0.filter (fun p => ¬ p ≤ Nat.floor Zc)
  have hdisj_gt : Disjoint (S1.filter (fun p => ¬ p ≤ Nat.floor Zc)) (S0.filter (fun p => ¬ p ≤ Nat.floor Zc)) := by
    rw [Finset.disjoint_left]; intro p h1 h0
    exact hdisj_med (N - p) (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp h0).1).2
  have hgt_pt : ∀ p ∈ S_gt,
      primeShiftWeight .linear N p ≤
        Real.log (N : ℝ) * (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
          S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ))) := fun p hp => by
    have hpI : p < N ∧ p.Prime ∧ Zc < (p : ℝ) := by
      simp only [S_gt, Finset.mem_union, Finset.mem_filter, S1, S0, sievedPrimesReal, Finset.mem_range] at hp
      rcases hp with ⟨⟨⟨h1, h2, _, _⟩, _⟩, hgt⟩ | ⟨⟨⟨h1, h2, _, _⟩, _⟩, hgt⟩ <;>
        exact ⟨h1, h2, (Nat.lt_floor_add_one Zc).trans_le (by exact_mod_cast (by omega : Nat.floor Zc + 1 ≤ p))⟩
    have hS1 : (1 : ℝ) ≤ S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ))) := by
      have habs : Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)) = p := by omega
      rw [habs]
      have hnd : ∀ ℓ ∈ allOddSievePrimes N Zc, ¬ ℓ ∣ p := fun ℓ hℓ hdvd => by
        simp only [allOddSievePrimes, Finset.mem_filter, Finset.mem_Ioc] at hℓ
        have heq := (Nat.prime_dvd_prime_iff_eq hℓ.2.1 hpI.2.1).mp hdvd
        have hle : (p : ℝ) ≤ Zc := heq ▸ ((Nat.cast_le.mpr hℓ.1.2).trans (Nat.floor_le (Real.exp_pos _).le))
        linarith [hpI.2.2]
      have h := hS_ev p
      have h1 : (if ∀ ℓ ∈ allOddSievePrimes N Zc, ¬ ℓ ∣ p then (1 : ℝ) else 0) = 1 := by
        split_ifs; rfl
      rwa [h1] at h
    have hsub_pos : (0 : ℝ) < ((N - p : ℕ) : ℝ) / (N : ℝ) := by
      have : 0 < N - p := by omega
      exact div_pos (Nat.cast_pos.mpr this) hNR
    have hsub_le1 : ((N - p : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one hNR).mpr (Nat.cast_le.mpr (Nat.sub_le N p))
    have hkern_eq : (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re = 1 - (p : ℝ) / (N : ℝ) := by
      unfold logSmoothLinearKernelC
      simp only [hsub_pos, hsub_le1, ↓reduceIte, Complex.ofReal_re]
      rw [Nat.cast_sub hpI.1.le, sub_div, div_self hNR.ne']
    unfold primeShiftWeight modeWeight; dsimp only
    rw [hkern_eq]
    have hlog_le : Real.log (p : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (Nat.cast_pos.mpr hpI.2.1.pos) (Nat.cast_le.mpr hpI.1.le)
    have h1m_nn : 0 ≤ 1 - (p : ℝ) / (N : ℝ) := sub_nonneg.mpr ((div_le_one hNR).mpr (Nat.cast_le.mpr hpI.1.le))
    calc Real.log (p : ℝ) * (1 - (p : ℝ) / (N : ℝ))
        ≤ Real.log (N : ℝ) * (1 - (p : ℝ) / (N : ℝ)) := mul_le_mul_of_nonneg_right hlog_le h1m_nn
      _ = Real.log (N : ℝ) * (1 - (p : ℝ) / (N : ℝ)) * 1 := (mul_one _).symm
      _ ≤ Real.log (N : ℝ) * (1 - (p : ℝ) / (N : ℝ)) * S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ))) :=
          mul_le_mul_of_nonneg_left hS1 (by positivity)
  have hgt_bd :
      (1 / 2 : ℝ) * (∑ p ∈ S1.filter (fun p => ¬ p ≤ Nat.floor Zc), primeShiftWeight .linear N p) +
      (∑ p ∈ S0.filter (fun p => ¬ p ≤ Nat.floor Zc), primeShiftWeight .linear N p) ≤
      Real.log (N : ℝ) * coarseWindowTotalWeight N wins S_sw := by
    have hstep1 :
        (1 / 2 : ℝ) * (∑ p ∈ S1.filter (fun p => ¬ p ≤ Nat.floor Zc), primeShiftWeight .linear N p) +
        (∑ p ∈ S0.filter (fun p => ¬ p ≤ Nat.floor Zc), primeShiftWeight .linear N p) ≤
        Real.log (N : ℝ) * ∑ p ∈ S_gt,
          (wins.map fun w => (1 / (w.facDen : ℝ)) * winHit N w (N - p)).sum *
            (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
            S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ))) := by
      rw [Finset.sum_union hdisj_gt, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_sum fun p hp => ?_)
      · have h1 := hcover_one p hp
        have h2 := hgt_pt p (Finset.mem_union_left _ hp)
        have h3 : (1 / 2 : ℝ) * primeShiftWeight .linear N p ≤
            (1 / 2 : ℝ) * (Real.log (N : ℝ) * (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
              S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
        have h4 : (1 / 2 : ℝ) * ((logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
              S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))) ≤
            (wins.map fun w => (1 / (w.facDen : ℝ)) * winHit N w (N - p)).sum *
              ((logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
              S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (hkern_nn _) (hS_nn _))
        have h5 := mul_le_mul_of_nonneg_left h4 hlogN_nn
        linarith
      · have h1 := hcover_zero p hp
        have h2 := hgt_pt p (Finset.mem_union_right _ hp)
        have h4 : (1 : ℝ) * ((logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
              S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))) ≤
            (wins.map fun w => (1 / (w.facDen : ℝ)) * winHit N w (N - p)).sum *
              ((logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
              S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (hkern_nn _) (hS_nn _))
        have h5 := mul_le_mul_of_nonneg_left h4 hlogN_nn
        linarith
    -- Swap `∑ p ∈ S_gt` inside `wins` and `∑ q, ∑ r, ∑ s`!
    have hstep2 :
        (∑ p ∈ S_gt,
          (wins.map fun w => (1 / (w.facDen : ℝ)) * winHit N w (N - p)).sum *
            (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
            S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))) ≤
        coarseWindowTotalWeight N wins S_sw := by
      have hswap_list : ∀ ws : List CoarseWindowU,
          (∑ p ∈ S_gt,
            (ws.map fun w => (1 / (w.facDen : ℝ)) * winHit N w (N - p)).sum *
              (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
              S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))) =
          (ws.map fun w =>
            (1 / (w.facDen : ℝ)) *
              ∑ p ∈ S_gt, winHit N w (N - p) *
                (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
                S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))).sum := by
        intro ws; induction ws with
        | nil => simp
        | cons w tl ih =>
          simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
          congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      rw [hswap_list wins]
      unfold coarseWindowTotalWeight
      have hlist_le : ∀ (ws : List CoarseWindowU) (f g : CoarseWindowU → ℝ),
          (∀ w ∈ ws, f w ≤ g w) → (ws.map f).sum ≤ (ws.map g).sum := by
        intro ws f g hfg; induction ws with
        | nil => simp
        | cons w tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hfg w (List.mem_cons_self ..)) (ih fun w' hw' => hfg w' (List.mem_cons_of_mem w hw'))
      refine hlist_le wins _ _ fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      -- Swap `∑ p ∈ S_gt` inside `∑ q, ∑ r, ∑ s`
      have hinner_swap :
          (∑ p ∈ S_gt, winHit N w (N - p) *
            (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
            S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))) =
          ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
            ∑ p ∈ S_gt,
              (if q * r * s = N - p then coarseWinWS w s else 0) *
                (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
                S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ))) := by
        unfold winHit
        simp_rw [Finset.sum_mul]
        calc _ = ∑ q ∈ coarseWinQ N w, ∑ p ∈ S_gt, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
                    (if q * r * s = N - p then coarseWinWS w s else 0) *
                      (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
                      S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ))) := Finset.sum_comm
          _ = ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ p ∈ S_gt, ∑ s ∈ coarseWinS N w, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hinner_swap]
      refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
      have hterm_nn : 0 ≤ coarseWinWS w s *
          (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re *
          S_sw.eval (Int.natAbs ((N : ℤ) - ((q * r * s : ℕ) : ℤ))) :=
        mul_nonneg (mul_nonneg (trapezoidWindow_nonneg _ _ _ _ _) (hkern_nn _)) (hS_nn _)
      have hfilt_eq :
          (∑ p ∈ S_gt, (if q * r * s = N - p then coarseWinWS w s else 0) *
              (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
              S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))) =
          ∑ _p ∈ S_gt.filter (fun p => q * r * s = N - p),
            coarseWinWS w s * (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re *
              S_sw.eval (Int.natAbs ((N : ℤ) - ((q * r * s : ℕ) : ℤ))) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h : q * r * s = N - p
        · simp [h]
        · simp [h]
      rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul]
      have hcard_le1 : (S_gt.filter (fun p => q * r * s = N - p)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun p1 h1 p2 h2 => ?_
        have hp1N : p1 < N := by
          have hp := (Finset.mem_filter.mp h1).1
          simp only [S_gt, Finset.mem_union, Finset.mem_filter, S1, S0, sievedPrimesReal, Finset.mem_range] at hp
          rcases hp with ⟨⟨⟨h, _⟩, _⟩, _⟩ | ⟨⟨⟨h, _⟩, _⟩, _⟩ <;> exact h
        have hp2N : p2 < N := by
          have hp := (Finset.mem_filter.mp h2).1
          simp only [S_gt, Finset.mem_union, Finset.mem_filter, S1, S0, sievedPrimesReal, Finset.mem_range] at hp
          rcases hp with ⟨⟨⟨h, _⟩, _⟩, _⟩ | ⟨⟨⟨h, _⟩, _⟩, _⟩ <;> exact h
        have he1 := (Finset.mem_filter.mp h1).2
        have he2 := (Finset.mem_filter.mp h2).2
        omega
      have hcR : ((S_gt.filter (fun p => q * r * s = N - p)).card : ℝ) ≤ 1 := by exact_mod_cast hcard_le1
      calc ((S_gt.filter (fun p => q * r * s = N - p)).card : ℝ) * _
          ≤ 1 * _ := mul_le_mul_of_nonneg_right hcR hterm_nn
        _ = _ := one_mul _
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hlogN_nn)
  unfold switchedTripleSum
  change (1 / 2 : ℝ) * (∑ p ∈ S1, primeShiftWeight .linear N p) + (∑ p ∈ S0, primeShiftWeight .linear N p) ≤ _
  rw [hS1_split, hS0_split]
  linarith only [hsmall_bd, hgt_bd]


end ChenRay.Switched
