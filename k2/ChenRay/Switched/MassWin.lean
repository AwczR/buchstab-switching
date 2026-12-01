import ChenRay.Switched.MassCell

/-!
# The windowed mass bound (`hmass`)

`window_mass_le`: for a window with cell lists `cq`, `cr` covering its `q`- and `r`-ranges,

`Σ_{q,r,s} τ(s) K(qrs/N) ≤ N · Σ_{c ∈ cq} Σ_{d ∈ cr} winH(c)·winH(d)·cellG (log N) w c d`.

`mass_le`: `log N · coarseWindowMass N wins ≤ massL wins cq cr (log N) · (N/2)`, i.e. `hmass` with
`massTot = massL … (log N)`, an explicit expression in `L = log N`.
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs Finset
open scoped Classical

lemma finset_sum_list_comm {ι κ : Type*} (Q : Finset ι) (cs : List κ) (g : κ → ι → ℝ) :
    ∑ q ∈ Q, (cs.map fun c => g c q).sum = (cs.map fun c => ∑ q ∈ Q, g c q).sum := by
  induction cs with
  | nil => simp
  | cons c t ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

lemma cover_le {ι κ : Type*} (Q : Finset ι) (cs : List κ) (P : κ → ι → Prop) (f : ι → ℝ)
    (hf : ∀ q ∈ Q, 0 ≤ f q) (hcov : ∀ q ∈ Q, ∃ c ∈ cs, P c q) :
    ∑ q ∈ Q, f q ≤ (cs.map fun c => ∑ q ∈ Q.filter (P c), f q).sum := by
  have h1 : ∀ q ∈ Q, f q ≤ (cs.map fun c => if P c q then f q else 0).sum := by
    intro q hq
    obtain ⟨c, hc, hP⟩ := hcov q hq
    refine le_trans (le_of_eq (ite_eq_left hP).symm) (List.single_le_sum (fun x hx => ?_) _
      (List.mem_map.mpr ⟨c, hc, rfl⟩))
    obtain ⟨c', -, rfl⟩ := List.mem_map.mp hx
    split_ifs; exacts [hf q hq, le_rfl]
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [finset_sum_list_comm]
  congr 1; refine List.map_congr_left fun c _ => ?_
  rw [Finset.sum_filter]

lemma cellSum_le (hGRH : CitedPremises.UpstreamGRHPremise) (N : ℕ) {lo hi : ℕ} {c : ℝ × ℝ}
    (hc : 19 ≤ c.1) :
    ∑ q ∈ ((Finset.Ioc (Nat.floor (Real.exp ((lo : ℝ) / 100000)))
        (Nat.floor (Real.exp ((hi : ℝ) / 100000)))).filter (fun p => p.Prime ∧ ¬ p ∣ N)).filter
          (InCell c), (1 : ℝ) / (q : ℝ) ≤ winH c.1 c.2 := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun _ _ _ => by positivity)
    (winSum_le hGRH N hc)
  simp only [Finset.mem_filter, Finset.mem_Ioc, InCell] at hq ⊢
  obtain ⟨⟨_, hpr, hnd⟩, h1, h2⟩ := hq
  exact ⟨⟨(Nat.floor_lt (Real.exp_pos _).le).mpr h1, Nat.le_floor h2⟩, hpr, hnd⟩

/-- The per-window cell expression. -/
noncomputable def winMassL (w : CoarseWindowU) (cq cr : List (ℝ × ℝ)) (L : ℝ) : ℝ :=
  (cq.map fun c => (cr.map fun d => winH c.1 c.2 * winH d.1 d.2 * cellG L w c d).sum).sum

theorem window_mass_le (hGRH : CitedPremises.UpstreamGRHPremise) (hU : PSumUp) (hL : PSumLow)
    {N : ℕ} (hN : 0 < N) (w : CoarseWindowU) (htp : 60 ≤ wTp w) (hth : wTh w ≤ 250)
    (cq cr : List (ℝ × ℝ)) (hcq : ∀ c ∈ cq, 19 ≤ c.1) (hcr : ∀ d ∈ cr, 19 ≤ d.1)
    (hcovq : ∀ q ∈ coarseWinQ N w, ∃ c ∈ cq, InCell c q)
    (hcovr : ∀ r ∈ coarseWinR N w, ∃ d ∈ cr, InCell d r) :
    ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
      coarseWinWS w s * (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re ≤
      (N : ℝ) * winMassL w cq cr (Real.log N) := by
  set F : ℕ → ℕ → ℝ := fun q r => ∑ s ∈ coarseWinS N w,
    coarseWinWS w s * (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re
  have hF : ∀ q r, 0 ≤ F q r := fun q r => Finset.sum_nonneg fun s _ =>
    mul_nonneg (trapezoidWindow_nonneg _ _ _ _ _) (kern_re_nonneg _)
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  change ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, F q r ≤ _
  refine (cover_le _ cq InCell _ (fun q _ => Finset.sum_nonneg fun r _ => hF q r) hcovq).trans ?_
  unfold winMassL
  rw [← List.sum_map_mul_left]
  refine list_sum_map_le _ _ _ fun c hc => ?_
  -- inner: split `r` by cells
  have hstep : ∀ q ∈ (coarseWinQ N w).filter (InCell c), ∑ r ∈ coarseWinR N w, F q r ≤
      (cr.map fun d => ∑ r ∈ (coarseWinR N w).filter (InCell d),
        (N : ℝ) / ((q : ℝ) * r) * cellG (Real.log N) w c d).sum := by
    intro q hq
    refine (cover_le _ cr InCell _ (fun r _ => hF q r) hcovr).trans
      (list_sum_map_le _ _ _ fun d _ => Finset.sum_le_sum fun r hr => ?_)
    exact pair_le hU hL hN w htp hth (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hr).2
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [finset_sum_list_comm, ← List.sum_map_mul_left]
  refine list_sum_map_le _ _ _ fun d hd => ?_
  have hsplit : ∑ q ∈ (coarseWinQ N w).filter (InCell c), ∑ r ∈ (coarseWinR N w).filter (InCell d),
      (N : ℝ) / ((q : ℝ) * r) * cellG (Real.log N) w c d =
      (N : ℝ) * cellG (Real.log N) w c d *
        ((∑ q ∈ (coarseWinQ N w).filter (InCell c), (1 : ℝ) / q) *
          (∑ r ∈ (coarseWinR N w).filter (InCell d), (1 : ℝ) / r)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [div_mul_div_comm, one_mul, mul_div_assoc', div_eq_mul_one_div]
    ring
  rw [hsplit]
  have hQ := cellSum_le hGRH N (lo := w.qLoU) (hi := w.qHiU) (hcq c hc)
  have hR := cellSum_le hGRH N (lo := w.rLoU) (hi := w.rHiU) (hcr d hd)
  have hQ0 : 0 ≤ ∑ q ∈ (coarseWinQ N w).filter (InCell c), (1 : ℝ) / q :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hR0 : 0 ≤ ∑ r ∈ (coarseWinR N w).filter (InCell d), (1 : ℝ) / r :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hG0 := cellG_nonneg (Real.log N) w c d
  have hprod := mul_le_mul hQ hR hR0 (hQ0.trans hQ)
  calc (N : ℝ) * cellG (Real.log N) w c d *
        ((∑ q ∈ (coarseWinQ N w).filter (InCell c), (1 : ℝ) / q) *
          (∑ r ∈ (coarseWinR N w).filter (InCell d), (1 : ℝ) / r))
      ≤ (N : ℝ) * cellG (Real.log N) w c d * (winH c.1 c.2 * winH d.1 d.2) :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg hNR hG0)
    _ = (N : ℝ) * (winH c.1 c.2 * winH d.1 d.2 * cellG (Real.log N) w c d) := by ring

/-- `massL`: the mass expression of a window list (units of `hmass`). -/
noncomputable def massL (wins : List CoarseWindowU) (cq cr : CoarseWindowU → List (ℝ × ℝ)) (L : ℝ) : ℝ :=
  (wins.map fun w => (1 / (w.facDen : ℝ)) * (2 * L * winMassL w (cq w) (cr w) L)).sum

theorem mass_le (hGRH : CitedPremises.UpstreamGRHPremise) (hU : PSumUp) (hL : PSumLow)
    {N : ℕ} (hN : 1 ≤ N) (wins : List CoarseWindowU) (cq cr : CoarseWindowU → List (ℝ × ℝ))
    (hw : ∀ w ∈ wins, 60 ≤ wTp w ∧ wTh w ≤ 250 ∧ (∀ c ∈ cq w, 19 ≤ c.1) ∧ (∀ d ∈ cr w, 19 ≤ d.1) ∧
      (∀ q ∈ coarseWinQ N w, ∃ c ∈ cq w, InCell c q) ∧ (∀ r ∈ coarseWinR N w, ∃ d ∈ cr w, InCell d r)) :
    Real.log N * coarseWindowMass N wins ≤ massL wins cq cr (Real.log N) * ((N : ℝ) / 2) := by
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  unfold coarseWindowMass massL
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_right]
  refine list_sum_map_le _ _ _ fun w hwm => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw w hwm
  have hb := window_mass_le hGRH hU hL (by omega) w h1 h2 (cq w) (cr w) h3 h4 h5 h6
  have hf : 0 ≤ 1 / (w.facDen : ℝ) := by positivity
  calc Real.log N * ((1 / (w.facDen : ℝ)) * ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w,
        ∑ s ∈ coarseWinS N w, coarseWinWS w s *
          (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re)
      ≤ Real.log N * ((1 / (w.facDen : ℝ)) * ((N : ℝ) * winMassL w (cq w) (cr w) (Real.log N))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hf) hlog
    _ = (1 / (w.facDen : ℝ)) * (2 * Real.log N * winMassL w (cq w) (cr w) (Real.log N)) *
          ((N : ℝ) / 2) := by ring

end ChenRay.Switched
