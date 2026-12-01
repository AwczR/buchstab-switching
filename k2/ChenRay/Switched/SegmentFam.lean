import ChenRay.Switched.Segment
import ChenRay.Switched.WinCover
import ChenRay.Switched.WinNP

/-!
# The switched side of a segment, with the family windows

`switched_segment_fam` combines `switched_segment_bound` with `famWindows_cover` (cover) and
`win_np_toSieve` (per-window remainder). All edges are in `10⁻⁵` units:
`log z = zU/10⁵`, `log y = yU/10⁵`, `log B = bU/10⁵ ≥ log N + 10⁻⁵`, and the `q`-pieces are `pairs`.

Remaining hypotheses (premise shapes for the certificate and data layers):
* `hD : DelMass L k T` (D4), `hsupp` (D5), `hM0 hMH hM1` (switched moments, D2);
* `hRV : Vall L ≤ RV · V_N(z)`;
* `hmass` (S4 prime-triple mass);
* `hHQ`, `hHR` (window harmonic sums), `hEnv` (GRH `s`-envelope), for each window.
-/

namespace ChenRay.Switched

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support BuchstabSwitchingK2.FiniteSlabs Finset
open scoped Classical
open Complex

lemma famWindows_props {pairs : List (ℕ × ℕ)} {yU bU : ℕ}
    (hpb : ∀ pr ∈ pairs, pr.1 + 2 * yU ≤ bU) :
    ∀ w ∈ famWindows pairs yU bU,
      ((∃ pr ∈ pairs, w.qLoU = pr.1) ∨ w.qLoU = yU) ∧ w.rLoU = yU ∧ yU ≤ w.sLoU := by
  intro w hw
  have hmed : ∀ w ∈ pairs.flatMap (fun (x : ℕ × ℕ) =>
      [(⟨4, x.1, x.2, yU, (bU - x.1) / 2, yU, (bU - x.1) / 2⟩ : CoarseWindowU),
       ⟨2, x.1, x.2, yU, (bU - x.1) / 2, (bU - x.1) / 2, bU - x.1 - yU⟩]),
      ((∃ pr ∈ pairs, w.qLoU = pr.1) ∨ w.qLoU = yU) ∧ w.rLoU = yU ∧ yU ≤ w.sLoU := by
    intro w hw
    obtain ⟨pr, hpr, hw'⟩ := List.mem_flatMap.1 hw
    have h2 := hpb pr hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨Or.inl ⟨pr, hpr, rfl⟩, rfl, le_rfl⟩
    · exact ⟨Or.inl ⟨pr, hpr, rfl⟩, rfl, by simp only; omega⟩
  unfold famWindows at hw
  simp only at hw
  split_ifs at hw with h3
  · rcases List.mem_append.1 hw with h | h
    · exact hmed w h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨Or.inr rfl, rfl, le_rfl⟩
      · exact ⟨Or.inr rfl, rfl, by simp only; omega⟩
  · exact hmed w hw

lemma exp_le_of_mem_win {N : ℕ} {loU hiU p : ℕ}
    (hp : p ∈ (Finset.Ioc (Nat.floor (Real.exp ((loU : ℝ) / 100000)))
      (Nat.floor (Real.exp ((hiU : ℝ) / 100000)))).filter (fun p => p.Prime ∧ ¬ p ∣ N)) :
    Real.exp ((loU : ℝ) / 100000) ≤ (p : ℝ) := (mem_win_gt hp).le

theorem switched_segment_fam {N : ℕ} (hN_pos : 0 < N) {zU yU bU : ℕ} {logZs a b v : ℝ}
    (ha2 : 2 ≤ a) (hlo : a ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ b)
    (hbU : Real.log (N : ℝ) + 1 / 100000 ≤ (bU : ℝ) / 100000)
    (hv_pos : 0 < v) (hv : v ≤ sieveVolume N (Real.exp ((zU : ℝ) / 100000)))
    (hz1 : 100000 ≤ zU) (hZ3 : 3 ≤ Real.exp ((zU : ℝ) / 100000))
    (hzs : logZs ≤ (yU : ℝ) / 100000 - 1 / 100)
    {L : List PItem} (h : PrimeList N L) (hP : Prob L) (k : ℤ)
    (hz : ∀ y ∈ L, (y.p : ℝ) ≤ Real.exp logZs)
    {Tg : ℝ} (hT : 0 ≤ 1 + Tg) (hD : DelMass L k Tg)
    {RV : ℝ} (hRV : Vall L ≤ RV * sieveVolume N (Real.exp ((zU : ℝ) / 100000)))
    (pairs : List (ℕ × ℕ))
    (hpairs : ∀ u : ℝ, (zU : ℝ) / 100000 < u → u ≤ (yU : ℝ) / 100000 →
      u + 2 * ((yU : ℝ) / 100000) < (bU : ℝ) / 100000 →
      ∃ pr ∈ pairs, (pr.1 : ℝ) / 100000 < u ∧ u ≤ (pr.2 : ℝ) / 100000)
    (hpz : ∀ pr ∈ pairs, zU ≤ pr.1) (hpb : ∀ pr ∈ pairs, pr.1 + 2 * yU ≤ bU) (hzy : zU ≤ yU)
    {massTot : ℝ}
    (hmass : Real.log (N : ℝ) * coarseWindowMass N (famWindows pairs yU bU) ≤ massTot * ((N : ℝ) / 2))
    (HQ HR cE sE fE : CoarseWindowU → ℝ)
    (hHQ : ∀ w ∈ famWindows pairs yU bU, ∑ q ∈ coarseWinQ N w, (1 : ℝ) / (q : ℝ) ≤ HQ w)
    (hHR : ∀ w ∈ famWindows pairs yU bU, ∑ r ∈ coarseWinR N w, (1 : ℝ) / (r : ℝ) ≤ HR w)
    (hcsf : ∀ w ∈ famWindows pairs yU bU, 0 ≤ cE w ∧ 0 ≤ sE w ∧ 0 ≤ fE w)
    (hEnv : ∀ w ∈ famWindows pairs yU bU, ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f),
      ψ.IsPrimitive → ψ ≠ 1 → ∀ t : ℝ,
      ‖trapezoidPrimeSum ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (1 / 100) N ψ t‖ ≤
        cE w + sE w * Real.log (f : ℝ) + fE w * Real.log (4 + |t|))
    {M0 MH M1 INFL : ℝ} (hM0 : M true k (L.map (scale (uw 0))) ≤ M0)
    (hMH : M true k (L.map (scale (uw 1))) ≤ MH) (hM1 : M true k (L.map (scale (uw 2))) ≤ M1)
    (hINFL : 0 ≤ INFL)
    (hsupp : ∀ d ∈ (toSieve h k).supp, (toSieve h k).wt d ≠ 0 → Real.log (d : ℝ) ≤ INFL) :
    switchedTripleSum .linear N (Real.exp ((zU : ℝ) / 100000)) (Real.exp ((yU : ℝ) / 100000)) ≤
      ((2 * b / v) * Real.exp (logZs - a) +
        (1 + Tg) * ((Real.exp ((zU : ℝ) / 100000) - 1) / (Real.exp ((zU : ℝ) / 100000) - 2)) * RV * massTot +
        (2 * a * Real.exp (-a / 2) / v) *
          ((famWindows pairs yU bU).map fun w => (1 / (w.facDen : ℝ)) *
            winE (HQ w) (Real.exp ((w.qHiU : ℝ) / 100000)) (HR w) (Real.exp ((w.rHiU : ℝ) / 100000))
              (cE w) (sE w) (fE w) M0 MH M1 INFL).sum) *
      (modeVolumeX .linear (N : ℝ) * sieveVolume N (Real.exp ((zU : ℝ) / 100000))) := by
  set wins := famWindows pairs yU bU
  have hprops := famWindows_props hpb
  have hcov := famWindows_cover (N := N) (zU := zU) pairs hbU hpairs (Real.exp logZs)
  have hzs' : Real.exp logZs ≤ Real.exp ((yU : ℝ) / 100000 - 1 / 100) := Real.exp_le_exp.2 hzs
  have hy_mono : ∀ u : ℕ, yU ≤ u → Real.exp ((yU : ℝ) / 100000 - 1 / 100) ≤ Real.exp ((u : ℝ) / 100000 - 1 / 100) :=
    fun u hu => Real.exp_le_exp.2 (by have : (yU : ℝ) ≤ u := by exact_mod_cast hu
                                      linarith [div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 100000)])
  have hrz : ∀ w ∈ wins, Real.exp logZs ≤ Real.exp ((w.rLoU : ℝ) / 100000) := fun w hw => by
    rw [(hprops w hw).2.1]; exact hzs'.trans (Real.exp_le_exp.2 (by linarith))
  have hsz : ∀ w ∈ wins, Real.exp logZs ≤ Real.exp ((w.sLoU : ℝ) / 100000 - 1 / 100) := fun w hw =>
    hzs'.trans (hy_mono _ (hprops w hw).2.2)
  have hqLo : ∀ w ∈ wins, zU ≤ w.qLoU := fun w hw => by
    rcases (hprops w hw).1 with ⟨pr, hpr, he⟩ | he
    · rw [he]; exact hpz pr hpr
    · rw [he]; exact hzy
  have hqZ : ∀ w ∈ wins, ∀ q ∈ coarseWinQ N w, Real.exp ((zU : ℝ) / 100000) ≤ (q : ℝ) := fun w hw q hq =>
    (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by exact_mod_cast hqLo w hw) (by norm_num))).trans
      (exp_le_of_mem_win hq)
  refine switched_segment_bound hN_pos ha2 hlo hhi hv_pos hv hZ3 h hP k hz hT hD hRV wins hcov hqZ
    hrz hsz hmass _ fun w hw => ?_
  have hc := hcsf w hw
  exact win_np_toSieve hN_pos h hP.1 k hz (hsz w hw) (hz1.trans (hqLo w hw))
    (by rw [(hprops w hw).2.1]; exact hz1.trans hzy) (hHQ w hw) (hHR w hw) hc.1 hc.2.1 hc.2.2
    (hEnv w hw) hM0 hMH hM1 hINFL hsupp

end ChenRay.Switched
