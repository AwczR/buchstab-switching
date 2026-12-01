import ChenRay.Switched.Windows

/-!
# The family windows cover the switched triples

`famWindows pairs yU bU` is k2's family construction (`buildCoarseFamilyWindows`) with the
`q`-pieces `pairs` free (k2 fixes three pieces at 54% and 80%) and all edges in `10⁻⁵` units:
for each piece `(lU, rU]`, the windows `F1` (coefficient `1/4`: `r, s ∈ (y, C]`) and
`F2` (`1/2`: `r ∈ (y, C]`, `s ∈ [C, B/(q y)]`) with `log C = (log B - lU)/2`; and, when
`3 log y < log B`, the zero-medium windows `D` (`1/6`) and `D'` (`1/2`).

`famWindows_cover`: they satisfy `WinCover` whenever `log N + 10⁻⁵ ≤ log B` and the pieces cover
every `log q ∈ (log z, log y]` with `log q + 2 log y < log B`. The proof is k2's
(`coarse_windows_cover_switchedTripleSum`, cover part) with these parameters.
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2.FiniteSlabs Finset
open scoped Classical

/-- The family windows. -/
def famWindows (pairs : List (ℕ × ℕ)) (yU bU : ℕ) : List CoarseWindowU :=
  let med := pairs.flatMap fun (lU, rU) =>
    [⟨4, lU, rU, yU, (bU - lU) / 2, yU, (bU - lU) / 2⟩,
     ⟨2, lU, rU, yU, (bU - lU) / 2, (bU - lU) / 2, bU - lU - yU⟩]
  if 3 * yU + 1 ≤ bU then
    med ++ [⟨6, yU, (bU - yU) / 2, yU, (bU - yU) / 2, yU, (bU - yU) / 2⟩,
      ⟨2, yU, (bU - yU) / 2, yU, (bU - yU) / 2, (bU - yU) / 2, bU - 2 * yU⟩]
  else med

set_option maxHeartbeats 1600000 in
theorem famWindows_cover {N zU yU bU : ℕ} (pairs : List (ℕ × ℕ))
    (hb : Real.log (N : ℝ) + 1 / 100000 ≤ (bU : ℝ) / 100000)
    (hpairs : ∀ u : ℝ, (zU : ℝ) / 100000 < u → u ≤ (yU : ℝ) / 100000 →
      u + 2 * ((yU : ℝ) / 100000) < (bU : ℝ) / 100000 →
      ∃ pr ∈ pairs, (pr.1 : ℝ) / 100000 < u ∧ u ≤ (pr.2 : ℝ) / 100000) (zs : ℝ) :
    WinCover N (Real.exp ((zU : ℝ) / 100000)) (Real.exp ((yU : ℝ) / 100000)) zs
      (famWindows pairs yU bU) := by
  set wins := famWindows pairs yU bU
  have hhit_nn : ∀ w n, 0 ≤ winHit N w n := fun w n =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl
  have hsingle_hit : ∀ (w : CoarseWindowU) (q r s n : ℕ),
      q ∈ coarseWinQ N w → r ∈ coarseWinR N w → s ∈ coarseWinS N w →
      q * r * s = n → coarseWinWS w s ≤ winHit N w n := fun w q r s n hq hr hs hmul => by
    unfold winHit
    have hs1 : coarseWinWS w s ≤ ∑ s' ∈ coarseWinS N w, if q * r * s' = n then coarseWinWS w s' else 0 := by
      have hle := Finset.single_le_sum (f := fun s' => if q * r * s' = n then coarseWinWS w s' else 0)
        (fun s' _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hs
      simpa [hmul] using hle
    have hr1 : (∑ s' ∈ coarseWinS N w, if q * r * s' = n then coarseWinWS w s' else 0) ≤
        ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q * r' * s' = n then coarseWinWS w s' else 0 :=
      Finset.single_le_sum (f := fun r' => ∑ s' ∈ coarseWinS N w, if q * r' * s' = n then coarseWinWS w s' else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hr
    have hq1 : (∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q * r' * s' = n then coarseWinWS w s' else 0) ≤
        ∑ q' ∈ coarseWinQ N w, ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q' * r' * s' = n then coarseWinWS w s' else 0 :=
      Finset.single_le_sum (f := fun q' => ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q' * r' * s' = n then coarseWinWS w s' else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hq
    exact hs1.trans (hr1.trans hq1)
  have htwo_hit_rs : ∀ (w : CoarseWindowU) (q r s n : ℕ), r ≠ s →
      q ∈ coarseWinQ N w → r ∈ coarseWinR N w → s ∈ coarseWinR N w →
      r ∈ coarseWinS N w → s ∈ coarseWinS N w →
      q * r * s = n → coarseWinWS w s + coarseWinWS w r ≤ winHit N w n := fun w q r s n hne hq hrR hsR hrS hsS hmul => by
    unfold winHit
    have hpair : coarseWinWS w s + coarseWinWS w r ≤
        ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q * r' * s' = n then coarseWinWS w s' else 0 := by
      have h1 : coarseWinWS w s ≤ ∑ s' ∈ coarseWinS N w, if q * r * s' = n then coarseWinWS w s' else 0 := by
        have := Finset.single_le_sum (f := fun s' => if q * r * s' = n then coarseWinWS w s' else 0)
          (fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hsS
        simpa [hmul] using this
      have h2 : coarseWinWS w r ≤ ∑ s' ∈ coarseWinS N w, if q * s * s' = n then coarseWinWS w s' else 0 := by
        have hmul' : q * s * r = n := by rw [← hmul]; ring
        have := Finset.single_le_sum (f := fun s' => if q * s * s' = n then coarseWinWS w s' else 0)
          (fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hrS
        simpa [hmul'] using this
      have hsub : ({r, s} : Finset ℕ) ⊆ coarseWinR N w := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun r' => ∑ s' ∈ coarseWinS N w, if q * r' * s' = n then coarseWinWS w s' else 0)
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl)
      rw [Finset.sum_pair hne] at hsum2
      linarith
    have hq1 : (∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q * r' * s' = n then coarseWinWS w s' else 0) ≤
        ∑ q' ∈ coarseWinQ N w, ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q' * r' * s' = n then coarseWinWS w s' else 0 :=
      Finset.single_le_sum (f := fun q' => ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q' * r' * s' = n then coarseWinWS w s' else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hq
    exact hpair.trans hq1
  have htwo_hit_qr : ∀ (w : CoarseWindowU) (q r s n : ℕ), q ≠ r →
      q ∈ coarseWinQ N w → r ∈ coarseWinQ N w →
      q ∈ coarseWinR N w → r ∈ coarseWinR N w → s ∈ coarseWinS N w →
      q * r * s = n → 2 * coarseWinWS w s ≤ winHit N w n := fun w q r s n hne hqQ hrQ hqR hrR hsS hmul => by
    unfold winHit
    have h1 : coarseWinWS w s ≤ ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q * r' * s' = n then coarseWinWS w s' else 0 := by
      have ha : coarseWinWS w s ≤ ∑ s' ∈ coarseWinS N w, if q * r * s' = n then coarseWinWS w s' else 0 := by
        have := Finset.single_le_sum (f := fun s' => if q * r * s' = n then coarseWinWS w s' else 0)
          (fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hsS
        simpa [hmul] using this
      exact ha.trans (Finset.single_le_sum (f := fun r' => ∑ s' ∈ coarseWinS N w, if q * r' * s' = n then coarseWinWS w s' else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hrR)
    have h2 : coarseWinWS w s ≤ ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if r * r' * s' = n then coarseWinWS w s' else 0 := by
      have hmul' : r * q * s = n := by rw [← hmul]; ring
      have ha : coarseWinWS w s ≤ ∑ s' ∈ coarseWinS N w, if r * q * s' = n then coarseWinWS w s' else 0 := by
        have := Finset.single_le_sum (f := fun s' => if r * q * s' = n then coarseWinWS w s' else 0)
          (fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hsS
        simpa [hmul'] using this
      exact ha.trans (Finset.single_le_sum (f := fun r' => ∑ s' ∈ coarseWinS N w, if r * r' * s' = n then coarseWinWS w s' else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hqR)
    have hsub : ({q, r} : Finset ℕ) ⊆ coarseWinQ N w := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun q' => ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q' * r' * s' = n then coarseWinWS w s' else 0)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl)
    rw [Finset.sum_pair hne] at hsum2
    linarith
  have hsix_hit : ∀ (w : CoarseWindowU) (q r s n : ℕ), q < r → r < s →
      q ∈ coarseWinQ N w → r ∈ coarseWinQ N w → s ∈ coarseWinQ N w →
      q ∈ coarseWinR N w → r ∈ coarseWinR N w → s ∈ coarseWinR N w →
      q ∈ coarseWinS N w → r ∈ coarseWinS N w → s ∈ coarseWinS N w →
      coarseWinWS w q = 1 → coarseWinWS w r = 1 → coarseWinWS w s = 1 →
      q * r * s = n → (6 : ℝ) ≤ winHit N w n := fun w q r s n hqr hrs hqQ hrQ hsQ hqR hrR hsR hqS hrS hsS h1q h1r h1s hmul => by
    unfold winHit
    have hsubQ : ({q, r, s} : Finset ℕ) ⊆ coarseWinQ N w := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hsum3 := Finset.sum_le_sum_of_subset_of_nonneg hsubQ
      (f := fun q' => ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q' * r' * s' = n then coarseWinWS w s' else 0)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl)
    have hpair_ge : ∀ a b c : ℕ, b ≠ c → b ∈ coarseWinR N w → c ∈ coarseWinR N w →
        b ∈ coarseWinS N w → c ∈ coarseWinS N w → coarseWinWS w b = 1 → coarseWinWS w c = 1 →
        a * b * c = n → (2 : ℝ) ≤ ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if a * r' * s' = n then coarseWinWS w s' else 0 := by
      intro a b c hbc hbR hcR hbS hcS h1b h1c habc
      have h1 : (1 : ℝ) ≤ ∑ s' ∈ coarseWinS N w, if a * b * s' = n then coarseWinWS w s' else 0 := by
        have := Finset.single_le_sum (f := fun s' => if a * b * s' = n then coarseWinWS w s' else 0)
          (fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hcS
        simpa [habc, h1c] using this
      have h2 : (1 : ℝ) ≤ ∑ s' ∈ coarseWinS N w, if a * c * s' = n then coarseWinWS w s' else 0 := by
        have habc' : a * c * b = n := by rw [← habc]; ring
        have := Finset.single_le_sum (f := fun s' => if a * c * s' = n then coarseWinWS w s' else 0)
          (fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hbS
        simpa [habc', h1b] using this
      have hsubR : ({b, c} : Finset ℕ) ⊆ coarseWinR N w := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsumR := Finset.sum_le_sum_of_subset_of_nonneg hsubR
        (f := fun r' => ∑ s' ∈ coarseWinS N w, if a * r' * s' = n then coarseWinWS w s' else 0)
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl)
      rw [Finset.sum_pair hbc] at hsumR; linarith
    have hq_ge : (2 : ℝ) ≤ _ := hpair_ge q r s hrs.ne hrR hsR hrS hsS h1r h1s hmul
    have hr_ge : (2 : ℝ) ≤ _ := hpair_ge r q s (lt_trans hqr hrs).ne hqR hsR hqS hsS h1q h1s (by rw [← hmul]; ring)
    have hs_ge : (2 : ℝ) ≤ _ := hpair_ge s q r hqr.ne hqR hrR hqS hrS h1q h1r (by rw [← hmul]; ring)
    have hnot_q : q ∉ ({r, s} : Finset ℕ) := by simp [hqr.ne, (lt_trans hqr hrs).ne]
    rw [Finset.sum_insert hnot_q, Finset.sum_pair hrs.ne] at hsum3
    linarith
  have hlist_mem_le : ∀ (w : CoarseWindowU) (n : ℕ), w ∈ wins →
      (1 / (w.facDen : ℝ)) * winHit N w n ≤ (wins.map fun w' => (1 / (w'.facDen : ℝ)) * winHit N w' n).sum := by
    intro w n hw
    have hgen : ∀ (ws : List CoarseWindowU), w ∈ ws →
        (1 / (w.facDen : ℝ)) * winHit N w n ≤ (ws.map fun w' => (1 / (w'.facDen : ℝ)) * winHit N w' n).sum := by
      intro ws; induction ws with
      | nil => intro h; simp at h
      | cons a tl ih =>
        intro hmem
        simp only [List.map_cons, List.sum_cons]
        have htl_nn : 0 ≤ (tl.map fun w' => (1 / (w'.facDen : ℝ)) * winHit N w' n).sum :=
          List.sum_nonneg fun x hx => by
            rcases List.mem_map.mp hx with ⟨w', _, rfl⟩
            exact mul_nonneg (by positivity) (hhit_nn w' n)
        have ha_nn : 0 ≤ (1 / (a.facDen : ℝ)) * winHit N a n := mul_nonneg (by positivity) (hhit_nn a n)
        rcases List.mem_cons.mp hmem with rfl | htl
        · linarith
        · linarith [ih htl]
    exact hgen wins hw
  -- Helper: membership in `coarseWinQ/R/S` from log bounds!
  have hmem_Ioc_exp : ∀ (aU bU p : ℕ), p.Prime → ¬ p ∣ N →
      (aU : ℝ) / 100000 < Real.log (p : ℝ) → Real.log (p : ℝ) ≤ (bU : ℝ) / 100000 →
      p ∈ (Finset.Ioc (Nat.floor (Real.exp ((aU : ℝ) / 100000)))
                      (Nat.floor (Real.exp ((bU : ℝ) / 100000)))).filter (fun q => q.Prime ∧ ¬ q ∣ N) := by
    intro aU bU p hpr hnd hlo_p hhi_p
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr, hnd⟩
    · exact Nat.floor_lt (Real.exp_pos _).le |>.mpr ((Real.lt_log_iff_exp_lt hp_pos).mp hlo_p)
    · exact Nat.le_floor ((Real.log_le_iff_le_exp hp_pos).mp hhi_p)
  have hmem_S_and_one : ∀ (w : CoarseWindowU) (s : ℕ), s.Prime → ¬ s ∣ N →
      (w.sLoU : ℝ) / 100000 ≤ Real.log (s : ℝ) → Real.log (s : ℝ) ≤ (w.sHiU : ℝ) / 100000 →
      s ∈ coarseWinS N w ∧ coarseWinWS w s = 1 := by
    intro w s hpr hnd hlo_s hhi_s
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hpr.pos
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr, hnd⟩, ?_⟩
    · exact Nat.floor_lt (Real.exp_pos _).le |>.mpr ((Real.lt_log_iff_exp_lt hs_pos).mp (by linarith))
    · exact Nat.le_floor ((Real.log_le_iff_le_exp hs_pos).mp (by linarith))
    · exact trapezoidWindow_eq_one_of_mem_Icc (by norm_num) hlo_s hhi_s
  -- Helper: coprimality of prime divisor `q ∣ N - p` with `N` when `p < N, p.Prime, ¬ p ∣ N`!
  have hndvd_N : ∀ (p q : ℕ), p < N → p.Prime → ¬ p ∣ N → q.Prime → q ∣ N - p → ¬ q ∣ N := by
    intro p q hpN hp_pr hp_nd hq_pr hq_sub hqN
    have hqp : q ∣ p := by
      have h1 : N - (N - p) = p := Nat.sub_sub_self hpN.le
      rw [← h1]; exact Nat.dvd_sub hqN hq_sub
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).mp hqp
    exact hp_nd (heq ▸ hqN)
  -- common facts for a sieved prime `p` with `N - p = q r s`
  have hsetup : ∀ p ∈ sievedPrimesReal N (Real.exp ((zU : ℝ) / 100000)), ∀ q r s : ℕ,
      q.Prime → r.Prime → s.Prime → N - p = q * r * s →
      ¬ q ∣ N ∧ ¬ r ∣ N ∧ ¬ s ∣ N ∧
      Real.log (q : ℝ) + Real.log (r : ℝ) + Real.log (s : ℝ) + 1 / 100000 < (bU : ℝ) / 100000 := by
    intro p hp q r s hq_pr hr_pr hs_pr hmul
    have hpR := Finset.mem_filter.mp hp
    have hpN : p < N := Finset.mem_range.mp hpR.1
    have hp_pr : p.Prime := hpR.2.1
    have hp_nd : ¬ p ∣ N := hpR.2.2.1
    refine ⟨hndvd_N p q hpN hp_pr hp_nd hq_pr (by rw [hmul]; exact dvd_mul_of_dvd_left (dvd_mul_right q r) s),
      hndvd_N p r hpN hp_pr hp_nd hr_pr (by rw [hmul]; exact dvd_mul_of_dvd_left (dvd_mul_left r q) s),
      hndvd_N p s hpN hp_pr hp_nd hs_pr (by rw [hmul]; exact dvd_mul_left s (q * r)), ?_⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pr.pos
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pr.pos
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pr.pos
    have hprod_lt : (q : ℝ) * (r : ℝ) * (s : ℝ) < (N : ℝ) := by
      have hp_pos : 0 < p := hp_pr.pos
      have : q * r * s < N := by rw [← hmul]; omega
      exact_mod_cast this
    have h1 := Real.log_lt_log (by positivity) hprod_lt
    rw [Real.log_mul (by positivity) hs_pos.ne', Real.log_mul hq_pos.ne' hr_pos.ne'] at h1
    linarith
  intro p hp _
  constructor
  · -- one-medium: weight `1/2`
    intro hone
    obtain ⟨q, r, s, hq_pr, hr_pr, hs_pr, hZq, hqY, hYr, hrs, hmul⟩ := hone
    obtain ⟨hq_nd, hr_nd, hs_nd, hsum_log⟩ := hsetup p hp q r s hq_pr hr_pr hs_pr hmul
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pr.pos
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pr.pos
    have hlogq_gt : (zU : ℝ) / 100000 < Real.log (q : ℝ) := (Real.lt_log_iff_exp_lt hq_pos).mpr hZq
    have hlogq_le_y : Real.log (q : ℝ) ≤ (yU : ℝ) / 100000 := (Real.log_le_iff_le_exp hq_pos).mpr hqY
    have hlogr_gt : (yU : ℝ) / 100000 < Real.log (r : ℝ) := (Real.lt_log_iff_exp_lt hr_pos).mpr hYr
    have hlogs_gt : Real.log (r : ℝ) < Real.log (s : ℝ) := Real.log_lt_log hr_pos (by exact_mod_cast hrs)
    obtain ⟨⟨lU, rU⟩, hpair_mem, hlU_q, hrU_q⟩ :=
      hpairs (Real.log (q : ℝ)) hlogq_gt hlogq_le_y (by linarith)
    simp only at hlU_q hrU_q
    set smallU := (bU - lU) / 2
    set largeU := bU - lU - yU
    have hlU_lt_bU : lU + yU + 1 ≤ bU := by
      have h2 : ((lU + yU + 1 : ℕ) : ℝ) ≤ (bU : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    have hlogr_le_sm : Real.log (r : ℝ) ≤ (smallU : ℝ) / 100000 := by
      have h1 : bU - lU ≤ 2 * smallU + 1 := by omega
      have h2 : ((bU - lU : ℕ) : ℝ) ≤ (2 * smallU + 1 : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega : lU ≤ bU)] at h2
      linarith
    have hlogs_le_lg : Real.log (s : ℝ) ≤ (largeU : ℝ) / 100000 := by
      have hlg : (largeU : ℝ) = (bU : ℝ) - (lU : ℝ) - (yU : ℝ) := by
        dsimp [largeU]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      rw [hlg]; linarith
    have hwin_in : ∀ w', (w' = ⟨4, lU, rU, yU, smallU, yU, smallU⟩ ∨
        w' = ⟨2, lU, rU, yU, smallU, smallU, largeU⟩) → w' ∈ wins := by
      intro w' hor
      have hmed : w' ∈ pairs.flatMap (fun (x : ℕ × ℕ) =>
          [(⟨4, x.1, x.2, yU, (bU - x.1) / 2, yU, (bU - x.1) / 2⟩ : CoarseWindowU),
           ⟨2, x.1, x.2, yU, (bU - x.1) / 2, (bU - x.1) / 2, bU - x.1 - yU⟩]) :=
        List.mem_flatMap.mpr ⟨(lU, rU), hpair_mem, by simpa [smallU, largeU] using hor⟩
      dsimp only [wins, famWindows]
      split_ifs
      · exact List.mem_append_left _ hmed
      · exact hmed
    by_cases hs_sm : Real.log (s : ℝ) ≤ (smallU : ℝ) / 100000
    · set w4 : CoarseWindowU := ⟨4, lU, rU, yU, smallU, yU, smallU⟩
      have hw4_mem : w4 ∈ wins := hwin_in w4 (Or.inl rfl)
      have hqW : q ∈ coarseWinQ N w4 := hmem_Ioc_exp lU rU q hq_pr hq_nd hlU_q hrU_q
      have hrW : r ∈ coarseWinR N w4 := hmem_Ioc_exp yU smallU r hr_pr hr_nd hlogr_gt hlogr_le_sm
      have hsW : s ∈ coarseWinR N w4 := hmem_Ioc_exp yU smallU s hs_pr hs_nd (lt_trans hlogr_gt hlogs_gt) hs_sm
      have hrS := hmem_S_and_one w4 r hr_pr hr_nd hlogr_gt.le hlogr_le_sm
      have hsS := hmem_S_and_one w4 s hs_pr hs_nd (lt_trans hlogr_gt hlogs_gt).le hs_sm
      have h2 := htwo_hit_rs w4 q r s (N - p) hrs.ne hqW hrW hsW hrS.1 hsS.1 hmul.symm
      rw [hsS.2, hrS.2] at h2
      have h1 := hlist_mem_le w4 (N - p) hw4_mem
      have hfac4 : (w4.facDen : ℝ) = 4 := by dsimp [w4]
      rw [hfac4] at h1; linarith
    · set w2 : CoarseWindowU := ⟨2, lU, rU, yU, smallU, smallU, largeU⟩
      have hw2_mem : w2 ∈ wins := hwin_in w2 (Or.inr rfl)
      have hqW : q ∈ coarseWinQ N w2 := hmem_Ioc_exp lU rU q hq_pr hq_nd hlU_q hrU_q
      have hrW : r ∈ coarseWinR N w2 := hmem_Ioc_exp yU smallU r hr_pr hr_nd hlogr_gt hlogr_le_sm
      have hsS := hmem_S_and_one w2 s hs_pr hs_nd (le_of_not_ge hs_sm) hlogs_le_lg
      have h1_hit := hsingle_hit w2 q r s (N - p) hqW hrW hsS.1 hmul.symm
      rw [hsS.2] at h1_hit
      have h1 := hlist_mem_le w2 (N - p) hw2_mem
      have hfac2 : (w2.facDen : ℝ) = 2 := by dsimp [w2]
      rw [hfac2] at h1; linarith
  · -- zero-medium: weight `1`
    intro hzero
    obtain ⟨q, r, s, hq_pr, hr_pr, hs_pr, hYq, hqr, hrs, hmul⟩ := hzero
    obtain ⟨hq_nd, hr_nd, hs_nd, hsum_log⟩ := hsetup p hp q r s hq_pr hr_pr hs_pr hmul
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pr.pos
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pr.pos
    have hlogq_gt : (yU : ℝ) / 100000 < Real.log (q : ℝ) := (Real.lt_log_iff_exp_lt hq_pos).mpr hYq
    have hlogr_gt : Real.log (q : ℝ) < Real.log (r : ℝ) := Real.log_lt_log hq_pos (by exact_mod_cast hqr)
    have hlogs_gt : Real.log (r : ℝ) < Real.log (s : ℝ) := Real.log_lt_log hr_pos (by exact_mod_cast hrs)
    have h3y_lt_bU : 3 * yU + 1 ≤ bU := by
      have h2 : ((3 * yU + 1 : ℕ) : ℝ) ≤ (bU : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    set short0U := (bU - yU) / 2
    set long0U := bU - 2 * yU
    have hsum_rs_lt : Real.log (r : ℝ) + Real.log (s : ℝ) ≤ 2 * ((short0U : ℝ) / 100000) := by
      have h1 : bU - yU ≤ 2 * short0U + 1 := by omega
      have h2 : ((bU - yU : ℕ) : ℝ) ≤ (2 * short0U + 1 : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega : yU ≤ bU)] at h2
      linarith
    have hlogr_le_sh : Real.log (r : ℝ) ≤ (short0U : ℝ) / 100000 := by linarith
    have hlogq_le_sh : Real.log (q : ℝ) ≤ (short0U : ℝ) / 100000 := by linarith
    have hlogs_le_lg : Real.log (s : ℝ) ≤ (long0U : ℝ) / 100000 := by
      have hlg : (long0U : ℝ) = (bU : ℝ) - 2 * (yU : ℝ) := by
        dsimp [long0U]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hlg]; linarith
    have hwin0_in : ∀ w', (w' = ⟨6, yU, short0U, yU, short0U, yU, short0U⟩ ∨
        w' = ⟨2, yU, short0U, yU, short0U, short0U, long0U⟩) → w' ∈ wins := by
      intro w' hor
      dsimp only [wins, famWindows]
      simp only [h3y_lt_bU, ↓reduceIte]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inr hor
    by_cases hs_sh : Real.log (s : ℝ) ≤ (short0U : ℝ) / 100000
    · set w6 : CoarseWindowU := ⟨6, yU, short0U, yU, short0U, yU, short0U⟩
      have hw6_mem : w6 ∈ wins := hwin0_in w6 (Or.inl rfl)
      have hqQ : q ∈ coarseWinQ N w6 := hmem_Ioc_exp yU short0U q hq_pr hq_nd hlogq_gt hlogq_le_sh
      have hrQ : r ∈ coarseWinQ N w6 := hmem_Ioc_exp yU short0U r hr_pr hr_nd (lt_trans hlogq_gt hlogr_gt) hlogr_le_sh
      have hsQ : s ∈ coarseWinQ N w6 := hmem_Ioc_exp yU short0U s hs_pr hs_nd (lt_trans hlogq_gt (lt_trans hlogr_gt hlogs_gt)) hs_sh
      have hqS := hmem_S_and_one w6 q hq_pr hq_nd hlogq_gt.le hlogq_le_sh
      have hrS := hmem_S_and_one w6 r hr_pr hr_nd (lt_trans hlogq_gt hlogr_gt).le hlogr_le_sh
      have hsS := hmem_S_and_one w6 s hs_pr hs_nd (lt_trans hlogq_gt (lt_trans hlogr_gt hlogs_gt)).le hs_sh
      have h6 := hsix_hit w6 q r s (N - p) hqr hrs hqQ hrQ hsQ hqQ hrQ hsQ hqS.1 hrS.1 hsS.1 hqS.2 hrS.2 hsS.2 hmul.symm
      have h1 := hlist_mem_le w6 (N - p) hw6_mem
      have hfac6 : (w6.facDen : ℝ) = 6 := by dsimp [w6]
      rw [hfac6] at h1; linarith
    · set w2 : CoarseWindowU := ⟨2, yU, short0U, yU, short0U, short0U, long0U⟩
      have hw2_mem : w2 ∈ wins := hwin0_in w2 (Or.inr rfl)
      have hqQ : q ∈ coarseWinQ N w2 := hmem_Ioc_exp yU short0U q hq_pr hq_nd hlogq_gt hlogq_le_sh
      have hrQ : r ∈ coarseWinQ N w2 := hmem_Ioc_exp yU short0U r hr_pr hr_nd (lt_trans hlogq_gt hlogr_gt) hlogr_le_sh
      have hsS := hmem_S_and_one w2 s hs_pr hs_nd (le_of_not_ge hs_sh) hlogs_le_lg
      have h2 := htwo_hit_qr w2 q r s (N - p) hqr.ne hqQ hrQ hqQ hrQ hsS.1 hmul.symm
      rw [hsS.2] at h2
      have h1 := hlist_mem_le w2 (N - p) hw2_mem
      have hfac2 : (w2.facDen : ℝ) = 2 := by dsimp [w2]
      rw [hfac2] at h1; linarith

/-- Consecutive pieces `(e₀, e₁], (e₁, e₂], …` cover `(e₀, e_last]`. -/
lemma chain_covers : ∀ (z : ℕ) (es : List ℕ) (u : ℝ), (z : ℝ) / 100000 < u →
    u ≤ (((z :: es).getLast (List.cons_ne_nil _ _) : ℕ) : ℝ) / 100000 →
    ∃ pr ∈ (z :: es).zip es, (pr.1 : ℝ) / 100000 < u ∧ u ≤ (pr.2 : ℝ) / 100000
  | z, [], u, h1, h2 => by simp at h2; linarith
  | z, e :: es, u, h1, h2 => by
    by_cases he : u ≤ (e : ℝ) / 100000
    · exact ⟨(z, e), by simp, h1, he⟩
    · have h2' : u ≤ (((e :: es).getLast (List.cons_ne_nil _ _) : ℕ) : ℝ) / 100000 := by
        simpa [List.getLast_cons] using h2
      obtain ⟨pr, hpr, h⟩ := chain_covers e es u (lt_of_not_ge he) h2'
      exact ⟨pr, by simp only [List.zip_cons_cons, List.mem_cons]; exact Or.inr hpr, h⟩

/-- The `hpairs` condition of `famWindows_cover` for consecutive pieces starting at `zU` and
ending at or beyond `min(yU, bU - 2 yU)`. -/
lemma chain_hpairs {zU yU bU : ℕ} (es : List ℕ)
    (hlast : (yU : ℝ) ≤ ((zU :: es).getLast (List.cons_ne_nil _ _) : ℕ) ∨
      (bU : ℝ) - 2 * yU ≤ ((zU :: es).getLast (List.cons_ne_nil _ _) : ℕ)) :
    ∀ u : ℝ, (zU : ℝ) / 100000 < u → u ≤ (yU : ℝ) / 100000 →
      u + 2 * ((yU : ℝ) / 100000) < (bU : ℝ) / 100000 →
      ∃ pr ∈ (zU :: es).zip es, (pr.1 : ℝ) / 100000 < u ∧ u ≤ (pr.2 : ℝ) / 100000 := by
  intro u h1 h2 h3
  refine chain_covers zU es u h1 ?_
  rcases hlast with h | h
  · exact h2.trans (div_le_div_of_nonneg_right h (by norm_num))
  · have : u ≤ ((bU : ℝ) - 2 * yU) / 100000 := by rw [sub_div]; linarith
    exact this.trans (div_le_div_of_nonneg_right h (by norm_num))

end ChenRay.Switched
