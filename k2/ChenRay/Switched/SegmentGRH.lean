import ChenRay.Switched.EnvWin
import ChenRay.Switched.Ratio

/-!
# The switched side of a segment with the GRH prime-sum premises discharged

`switched_segment_grh` is `switched_segment_fam` with

* `hRV` from `Vall_le_RV` (`RV = RVexpr lzv ls b`, `ls = log z_s`; the volume level `exp lzv` is any
  `zU/10⁵ ≤ lzv ≤ ls`, e.g. the ordinary side's sieve level),
* `hHQ`, `hHR` from `famWindows_harm` (`HQ`, `HR` = `winH` of the window edges),
* `hEnv`, `hcsf` from `famWindows_env` (`cE = envC`, `sE = fE = envS`, zero bins `rS ℓS nbS` per
  window, chosen by the certificate).

Left as premises: `hD` (D4), `hsupp` (D5), the moments `hM0 hMH hM1` (D2), `hmass` (S4), the
volume lower bound `hv`, and the set identity `hset` of the switched list.
-/

namespace ChenRay.Switched

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support BuchstabSwitchingK2
  BuchstabSwitchingK2.FiniteSlabs Finset
open scoped Classical
open Complex

theorem switched_segment_grh (hGRH : CitedPremises.UpstreamGRHPremise) {N : ℕ} (heven : Even N)
    (hN_pos : 0 < N) {zU yU bU : ℕ} {lzv logZs a b v : ℝ}
    (ha2 : 2 ≤ a) (hlo : a ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ b)
    (hbU : Real.log (N : ℝ) + 1 / 100000 ≤ (bU : ℝ) / 100000)
    (hv_pos : 0 < v) (hv : v ≤ sieveVolume N (Real.exp lzv))
    (hz19 : 1900000 ≤ zU) (hy : 1601000 ≤ yU)
    (hzs : logZs ≤ (yU : ℝ) / 100000 - 1 / 100) (hzv : (zU : ℝ) / 100000 ≤ lzv) (hzls : lzv ≤ logZs)
    {L : List PItem} (h : PrimeList N L) (hP : Prob L) (k : ℤ)
    (hset : (L.map PItem.p).toFinset =
      (Finset.range (Nat.floor (Real.exp logZs) + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N))
    (hz : ∀ y ∈ L, (y.p : ℝ) ≤ Real.exp logZs)
    {Tg : ℝ} (hT : 0 ≤ 1 + Tg) (hD : DelMass L k Tg)
    (pairs : List (ℕ × ℕ))
    (hpairs : ∀ u : ℝ, (zU : ℝ) / 100000 < u → u ≤ (yU : ℝ) / 100000 →
      u + 2 * ((yU : ℝ) / 100000) < (bU : ℝ) / 100000 →
      ∃ pr ∈ pairs, (pr.1 : ℝ) / 100000 < u ∧ u ≤ (pr.2 : ℝ) / 100000)
    (hpz : ∀ pr ∈ pairs, zU ≤ pr.1) (hpb : ∀ pr ∈ pairs, pr.1 + 2 * yU ≤ bU) (hzy : zU ≤ yU)
    {massTot : ℝ}
    (hmass : Real.log (N : ℝ) * coarseWindowMass N (famWindows pairs yU bU) ≤ massTot * ((N : ℝ) / 2))
    (rS ℓS : CoarseWindowU → ℝ) (nbS : CoarseWindowU → ℕ)
    (hbins : ∀ w ∈ famWindows pairs yU bU, 0 ≤ rS w ∧ 0 < ℓS w ∧ 1 ≤ rS w + (nbS w - 1) * ℓS w)
    {M0 MH M1 INFL : ℝ} (hM0 : M true k (L.map (scale (uw 0))) ≤ M0)
    (hMH : M true k (L.map (scale (uw 1))) ≤ MH) (hM1 : M true k (L.map (scale (uw 2))) ≤ M1)
    (hINFL : 0 ≤ INFL)
    (hsupp : ∀ d ∈ (toSieve h k).supp, (toSieve h k).wt d ≠ 0 → Real.log (d : ℝ) ≤ INFL) :
    switchedTripleSum .linear N (Real.exp ((zU : ℝ) / 100000)) (Real.exp ((yU : ℝ) / 100000)) ≤
      ((2 * b / v) * Real.exp (logZs - a) +
        (1 + Tg) * ((Real.exp ((zU : ℝ) / 100000) - 1) / (Real.exp ((zU : ℝ) / 100000) - 2)) *
          RVexpr lzv logZs b * massTot +
        (2 * a * Real.exp (-a / 2) / v) *
          ((famWindows pairs yU bU).map fun w => (1 / (w.facDen : ℝ)) *
            winE (winH ((w.qLoU : ℝ) / 100000) ((w.qHiU : ℝ) / 100000))
              (Real.exp ((w.qHiU : ℝ) / 100000))
              (winH ((w.rLoU : ℝ) / 100000) ((w.rHiU : ℝ) / 100000))
              (Real.exp ((w.rHiU : ℝ) / 100000))
              (envC w b (rS w) (ℓS w) (nbS w)) (envS w (rS w) (ℓS w) (nbS w))
              (envS w (rS w) (ℓS w) (nbS w)) M0 MH M1 INFL).sum) *
      (modeVolumeX .linear (N : ℝ) * sieveVolume N (Real.exp lzv)) := by
  have hlz : (19 : ℝ) ≤ (zU : ℝ) / 100000 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 19 * 100000 ≤ zU)
  have hZ3 : 3 ≤ Real.exp ((zU : ℝ) / 100000) := by
    have := Real.add_one_le_exp ((zU : ℝ) / 100000); linarith
  have hRV := Vall_le_RV hGRH heven hN_pos h hset (hlz.trans hzv) hzls hhi
  have hH := famWindows_harm hGRH N hz19 hzy hpz hpb
  have hE := famWindows_env hGRH hN_pos hhi (hy := hy) hpb rS ℓS nbS hbins
  exact switched_segment_fam hN_pos ha2 hlo hhi hbU hv_pos hv (by omega) hZ3 hzs h hP k hz hT hD
    hRV pairs hpairs hpz hpb hzy hmass _ _ _ _ _ (fun w hw => (hH w hw).1) (fun w hw => (hH w hw).2)
    (fun w hw => ⟨(hE w hw).1.1, (hE w hw).1.2, (hE w hw).1.2⟩) (fun w hw => (hE w hw).2)
    hM0 hMH hM1 hINFL hsupp

end ChenRay.Switched
