import ChenRay.Switched.WinMain

/-!
# The switched side of a segment

`switched_segment_bound`: for `a ≤ log N ≤ b`, the switched triple sum is at most

`(endSw + mainSw + remSw) · X V_N(z)`, where `X = modeVolumeX .linear N = N/2` and
* `endSw = (2b/v) e^{log z_s - a}`;
* `mainSw = (1 + T) · (Z-1)/(Z-2) · RV · massTot`;
* `remSw = (2a e^{-a/2} / v) · Σ_w E_w / facDen_w`.

The inputs are
* the switched items `L` (`PrimeList`, `Prob`, all `p ≤ z_s`) and their deletion-monotone mass
  bound `DelMass L k T` (D4);
* `RV` with `Vall L ≤ RV · V_N(z)` (`Vall L = V_N(z_s)` by `Vall_eq_sieveVolume`);
* windows with `WinCover` (combinatorial cover), `q > Z`, `r, s > z_s`;
* the prime-triple mass `log N · coarseWindowMass ≤ massTot · N/2` (S4 prime sums);
* per-window nonprincipal bounds `‖np_w‖ ≤ √N E_w` (S5, `win_np_bound`).
-/

namespace ChenRay.Switched

open ChenRay.Rosser BuchstabSwitchingK2.FiniteSlabs Finset

theorem switched_segment_bound {N : ℕ} (hN_pos : 0 < N) {Z Zv Y logZs a b v : ℝ}
    (ha2 : 2 ≤ a) (hlo : a ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ b)
    (hv_pos : 0 < v) (hv : v ≤ sieveVolume N Zv) (hZ3 : 3 ≤ Z)
    {L : List PItem} (h : PrimeList N L) (hP : Prob L) (k : ℤ)
    (hz : ∀ y ∈ L, (y.p : ℝ) ≤ Real.exp logZs)
    {Tg : ℝ} (hT : 0 ≤ 1 + Tg) (hD : DelMass L k Tg)
    {RV : ℝ} (hRV : Vall L ≤ RV * sieveVolume N Zv)
    (wins : List CoarseWindowU)
    (hcov : WinCover N Z Y (Real.exp logZs) wins)
    (hqZ : ∀ w ∈ wins, ∀ q ∈ coarseWinQ N w, Z ≤ (q : ℝ))
    (hrz : ∀ w ∈ wins, Real.exp logZs ≤ Real.exp ((w.rLoU : ℝ) / 100000))
    (hsz : ∀ w ∈ wins, Real.exp logZs ≤ Real.exp ((w.sLoU : ℝ) / 100000 - 1 / 100))
    {massTot : ℝ} (hmass : Real.log (N : ℝ) * coarseWindowMass N wins ≤ massTot * ((N : ℝ) / 2))
    (E : CoarseWindowU → ℝ)
    (hnp : ∀ w ∈ wins, ‖coarseWinNonPrincipalSum N w (toSieve h k)‖ ≤ Real.sqrt (N : ℝ) * E w) :
    switchedTripleSum .linear N Z Y ≤
      ((2 * b / v) * Real.exp (logZs - a) +
        (1 + Tg) * ((Z - 1) / (Z - 2)) * RV * massTot +
        (2 * a * Real.exp (-a / 2) / v) * (wins.map fun w => (1 / (w.facDen : ℝ)) * E w).sum) *
      (modeVolumeX .linear (N : ℝ) * sieveVolume N Zv) := by
  set S := toSieve h k
  set zs := Real.exp logZs
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by linarith
  have hVZ_pos : 0 < sieveVolume N Zv := lt_of_lt_of_le hv_pos hv
  have hXV : modeVolumeX .linear (N : ℝ) * sieveVolume N Zv = (N : ℝ) / 2 * sieveVolume N Zv := by
    unfold modeVolumeX modeNormConst; rfl
  -- the sieve
  have hup : UpperFor N zs S := toSieve_upperFor h hP k hz
  have hpr : S.primesIn (allOddSievePrimes N zs) := toSieve_primesIn h k fun y hy =>
    Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by have := h.three y hy; omega,
      Nat.le_floor (hz y hy)⟩, h.prime y hy, h.ndvd y hy⟩
  have h1 := switched_le_windows hN_pos hlo hhi hv_pos hv hup wins hcov
  have h2 := winTotal_le hpr wins hrz hsz
  have h3 := winPrincipal_le h hT hD wins hZ3 hqZ
  -- principal
  have hcZ : 0 ≤ (Z - 1) / (Z - 2) := div_nonneg (by linarith) (by linarith)
  have hVall := Vall_nonneg h
  have hM_nn : 0 ≤ coarseWindowMass N wins := by
    unfold coarseWindowMass
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (trapezoidWindow_nonneg _ _ _ _ _) (kern_re_nonneg _))
  have hmassTot_nn : 0 ≤ massTot := by
    have : 0 ≤ massTot * ((N : ℝ) / 2) := (mul_nonneg hlogN_nn hM_nn).trans hmass
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hprin : Real.log (N : ℝ) * coarseWindowPrincipalSum N wins S ≤
      ((1 + Tg) * ((Z - 1) / (Z - 2)) * RV * massTot) *
        (modeVolumeX .linear (N : ℝ) * sieveVolume N Zv) := by
    have hA : 0 ≤ (1 + Tg) * ((Z - 1) / (Z - 2)) := mul_nonneg hT hcZ
    calc Real.log (N : ℝ) * coarseWindowPrincipalSum N wins S
        ≤ Real.log (N : ℝ) * ((1 + Tg) * Vall L * ((Z - 1) / (Z - 2)) * coarseWindowMass N wins) :=
          mul_le_mul_of_nonneg_left h3 hlogN_nn
      _ = ((1 + Tg) * ((Z - 1) / (Z - 2))) * Vall L * (Real.log (N : ℝ) * coarseWindowMass N wins) := by
          ring
      _ ≤ ((1 + Tg) * ((Z - 1) / (Z - 2))) * Vall L * (massTot * ((N : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hmass (mul_nonneg hA hVall)
      _ ≤ ((1 + Tg) * ((Z - 1) / (Z - 2))) * (RV * sieveVolume N Zv) * (massTot * ((N : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRV hA) (by positivity)
      _ = _ := by rw [hXV]; ring
  -- remainder
  set R := (wins.map fun w => (1 / (w.facDen : ℝ)) * E w).sum
  have hnp_sum : (wins.map fun w => (1 / (w.facDen : ℝ)) * ‖coarseWinNonPrincipalSum N w S‖).sum ≤
      Real.sqrt (N : ℝ) * R := by
    rw [← List.sum_map_mul_left]
    refine list_sum_map_le _ _ _ fun w hw => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hnp w hw) (by positivity)
  have hR_nn : 0 ≤ Real.sqrt (N : ℝ) * R := le_trans (List.sum_nonneg fun x hx => by
    obtain ⟨w, _, rfl⟩ := List.mem_map.1 hx; positivity) hnp_sum
  have hR0 : 0 ≤ R := nonneg_of_mul_nonneg_right (by linarith) (Real.sqrt_pos.2 hNR)
  have hsqrt : Real.sqrt (N : ℝ) = (N : ℝ) * Real.exp (-Real.log (N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hNR]
    have : Real.exp (Real.log (N : ℝ) * (1 / 2)) * Real.exp (Real.log (N : ℝ) * (1 / 2)) = (N : ℝ) := by
      rw [← Real.exp_add, show Real.log (N : ℝ) * (1 / 2) + Real.log (N : ℝ) * (1 / 2) =
        Real.log (N : ℝ) by ring, Real.exp_log hNR]
    have he : Real.exp (-Real.log (N : ℝ) / 2) * Real.exp (Real.log (N : ℝ) * (1 / 2)) = 1 := by
      rw [← Real.exp_add, show -Real.log (N : ℝ) / 2 + Real.log (N : ℝ) * (1 / 2) = 0 by ring,
        Real.exp_zero]
    nlinarith [Real.exp_pos (Real.log (N : ℝ) * (1 / 2))]
  have hanti := log_mul_exp_neg_half_antitone ha2 hlo
  have hrem : Real.log (N : ℝ) *
      (wins.map fun w => (1 / (w.facDen : ℝ)) * ‖coarseWinNonPrincipalSum N w S‖).sum ≤
      ((2 * a * Real.exp (-a / 2) / v) * R) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Zv) := by
    calc _ ≤ Real.log (N : ℝ) * (Real.sqrt (N : ℝ) * R) := mul_le_mul_of_nonneg_left hnp_sum hlogN_nn
      _ = (N : ℝ) * R * (Real.log (N : ℝ) * Real.exp (-Real.log (N : ℝ) / 2)) := by rw [hsqrt]; ring
      _ ≤ (N : ℝ) * R * (a * Real.exp (-a / 2)) := mul_le_mul_of_nonneg_left hanti (by positivity)
      _ = ((2 * a * Real.exp (-a / 2) / v) * R) * ((N : ℝ) / 2 * v) := by field_simp
      _ ≤ ((2 * a * Real.exp (-a / 2) / v) * R) * ((N : ℝ) / 2 * sieveVolume N Zv) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity)) ?_
          have : 0 ≤ a := by linarith
          positivity
      _ = _ := by rw [hXV]
  have h4 : Real.log (N : ℝ) * coarseWindowTotalWeight N wins S ≤
      Real.log (N : ℝ) * coarseWindowPrincipalSum N wins S + Real.log (N : ℝ) *
        (wins.map fun w => (1 / (w.facDen : ℝ)) * ‖coarseWinNonPrincipalSum N w S‖).sum := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h2 hlogN_nn
  have : ((2 * b / v) * Real.exp (logZs - a) + (1 + Tg) * ((Z - 1) / (Z - 2)) * RV * massTot +
      (2 * a * Real.exp (-a / 2) / v) * R) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Zv) =
      ((2 * b / v) * Real.exp (logZs - a)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Zv) +
      ((1 + Tg) * ((Z - 1) / (Z - 2)) * RV * massTot) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Zv) +
      ((2 * a * Real.exp (-a / 2) / v) * R) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Zv) := by ring
  rw [this]
  linarith

end ChenRay.Switched
