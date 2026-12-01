import ChenRay.Switched.Windows

/-!
# Principal and nonprincipal parts of the windowed weight

For the expanded switched sieve `toSieve h k`:

* `winTotal_le`: `coarseWindowTotalWeight ≤ coarseWindowPrincipalSum + Σ_w ‖np_w‖ / facDen`
  (k2's exact orthogonality split; needs every `r`, `s` of a window above `z_s`);
* `winPrincipal_le`: with the deletion-monotone mass `DelMass L k T` (D4),
  `coarseWindowPrincipalSum ≤ (1 + T) · Vall L · (Z-1)/(Z-2) · coarseWindowMass`, where
  `coarseWindowMass` is the pure prime-triple mass of the windows (no sieve);
* `logMom_le`: the log-weighted moments from the plain ones and the support bound `log d ≤ INFL` (D5).
-/

namespace ChenRay.Switched

open ChenRay.Rosser BuchstabSwitchingK2.FiniteSlabs Finset
open scoped Classical

/-- The windowed prime-triple mass. -/
noncomputable def coarseWindowMass (N : ℕ) (wins : List CoarseWindowU) : ℝ :=
  (wins.map fun w => (1 / (w.facDen : ℝ)) *
    ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
      coarseWinWS w s * (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re).sum

lemma kern_re_nonneg (u : ℝ) : 0 ≤ (logSmoothLinearKernelC (1 / 1000 : ℝ) u).re := by
  unfold logSmoothLinearKernelC
  split_ifs with h1 h2 h3
  · exact h1.le
  · rw [Complex.ofReal_re]
    have hl : Real.log u ≤ 1 / 1000 := by have := Real.log_le_log h1 h3; rwa [Real.log_exp] at this
    exact mul_nonneg h1.le (sub_nonneg.mpr ((div_le_one (by norm_num)).mpr hl))
  · simp
  · simp

lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- A prime above `zs` is coprime to every support element of a sieve with primes `≤ zs`. -/
lemma coprime_of_gt {N : ℕ} {zs : ℝ} {S : FinDivSieve N} (hpr : S.primesIn (allOddSievePrimes N zs))
    {p : ℕ} (hp : p.Prime) (hzp : zs < (p : ℝ)) : ∀ d ∈ S.supp, Nat.Coprime p d := by
  intro d hd
  refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hpd => ?_
  have hpP := Finset.mem_filter.1 (hpr d hd p hp hpd)
  have hple : p ≤ Nat.floor zs := (Finset.mem_Ioc.1 hpP.1).2
  have hz0 : 0 ≤ zs := le_trans zero_le_one
    (Nat.floor_pos.1 (lt_of_lt_of_le (by have := hp.two_le; omega) hple))
  have : (p : ℝ) ≤ zs := (Nat.cast_le.2 hple).trans (Nat.floor_le hz0)
  linarith

lemma mem_win_gt {N : ℕ} {lo : ℝ} {bU p : ℕ}
    (hp : p ∈ (Finset.Ioc (Nat.floor (Real.exp lo)) bU).filter (fun p => p.Prime ∧ ¬ p ∣ N)) :
    Real.exp lo < (p : ℝ) := by
  have h := Finset.mem_filter.1 hp
  exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ioc.1 h.1).1)

/-- The orthogonality split of the windowed weight. -/
theorem winTotal_le {N : ℕ} {zs : ℝ} {S : FinDivSieve N}
    (hpr : S.primesIn (allOddSievePrimes N zs)) (wins : List CoarseWindowU)
    (hrz : ∀ w ∈ wins, zs ≤ Real.exp ((w.rLoU : ℝ) / 100000))
    (hsz : ∀ w ∈ wins, zs ≤ Real.exp ((w.sLoU : ℝ) / 100000 - 1 / 100)) :
    coarseWindowTotalWeight N wins S ≤
      coarseWindowPrincipalSum N wins S +
      (wins.map fun w => (1 / (w.facDen : ℝ)) * ‖coarseWinNonPrincipalSum N w S‖).sum := by
  refine coarseWindowTotalWeight_le_principal_add_nonprincipal fun w hw d hd => ⟨fun r hr => ?_, fun s hs => ?_⟩
  · have hr' := Finset.mem_filter.1 hr
    exact coprime_of_gt hpr hr'.2.1 (lt_of_le_of_lt (hrz w hw) (mem_win_gt hr)) d hd
  · have hs' := Finset.mem_filter.1 hs
    exact coprime_of_gt hpr hs'.2.1 (lt_of_le_of_lt (hsz w hw) (mem_win_gt hs)) d hd

/-- The principal part of the windowed weight. -/
theorem winPrincipal_le {N : ℕ} {L : List PItem} (h : PrimeList N L) {k : ℤ} {Tg : ℝ}
    (hT : 0 ≤ 1 + Tg) (hD : DelMass L k Tg) (wins : List CoarseWindowU) {Z : ℝ} (hZ : 3 ≤ Z)
    (hqZ : ∀ w ∈ wins, ∀ q ∈ coarseWinQ N w, Z ≤ (q : ℝ)) :
    coarseWindowPrincipalSum N wins (toSieve h k) ≤
      (1 + Tg) * Vall L * ((Z - 1) / (Z - 2)) * coarseWindowMass N wins := by
  set C := (1 + Tg) * Vall L * ((Z - 1) / (Z - 2))
  have hmain : ∀ w ∈ wins, ∀ q ∈ coarseWinQ N w, (toSieve h k).mainNotDvd q ≤ C := by
    intro w hw q hq
    have hqp : q.Prime := (Finset.mem_filter.1 hq).2.1
    rw [toSieve_mainNotDvd h k hqp]
    have h1 := hD q hqp
    rw [Vdel_eq h] at h1
    have h2 := cq_le L hZ (hqZ w hw q hq)
    have hV := Vall_nonneg h
    calc _ ≤ Vall L * cq L q * (1 + Tg) := h1
      _ ≤ Vall L * ((Z - 1) / (Z - 2)) * (1 + Tg) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hV) hT
      _ = C := by ring
  unfold coarseWindowPrincipalSum coarseWindowMass
  rw [← List.sum_map_mul_left]
  refine list_sum_map_le _ _ _ fun w hw => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (hmain w hw q hq)
    (mul_nonneg (trapezoidWindow_nonneg _ _ _ _ _) (kern_re_nonneg _))

/-- Log-weighted moments from the plain ones under the support bound `log d ≤ INFL` (D5). -/
theorem logMom_le {N : ℕ} {S : FinDivSieve N} {INFL : ℝ}
    (hsupp : ∀ d ∈ S.supp, S.wt d ≠ 0 → Real.log (d : ℝ) ≤ INFL) (f : ℕ → ℝ)
    (hf : ∀ d ∈ S.supp, 0 ≤ f d) :
    ∑ d ∈ S.supp, |S.wt d| * f d * Real.log (d : ℝ) ≤ INFL * ∑ d ∈ S.supp, |S.wt d| * f d := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  by_cases h0 : S.wt d = 0
  · simp [h0]
  · rw [mul_comm INFL]
    exact mul_le_mul_of_nonneg_left (hsupp d hd h0) (mul_nonneg (abs_nonneg _) (hf d hd))

end ChenRay.Switched
