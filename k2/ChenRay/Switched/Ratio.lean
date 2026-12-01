import ChenRay.Switched.Principal
import BuchstabSwitchingK2.FiniteSlabs.PrimeGridSharedValid
import BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore

/-!
# The volume ratio `V_N(z_s) / V_N(Z)` (premise `hRV`)

For `Z = e^{lz}`, `z_s = e^{ls}`, `19 ≤ lz ≤ ls`, `log N ≤ b`, under GRH,

`V_N(z_s) ≤ RV(lz, ls, b) · V_N(Z)`, with

`RV = exp(-(log(ls/lz) - (9/2)/(lz·e^{lz/4}))) · exp((b/lz)·(e^{-lz}/(1 - 2e^{-lz})))`.

The proof wires k2's `sieveVolume_ratio_split` (all-odd-prime product times the compensation for
`p ∣ N`), the GRH survival bound `oddPrimeBinSurvival_bounds_sharp_of_grh` on `(Z, z_s]`, and
`missing_factor_analytic_bound`.
-/

namespace ChenRay.Switched

open ChenRay.Rosser ChenRay.Support BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs Finset

/-- The certificate-evaluable ratio factor. -/
noncomputable def RVexpr (lz ls b : ℝ) : ℝ :=
  Real.exp (-(Real.log (ls / lz) - (9 / 2 : ℝ) / (lz * Real.exp (lz / 4)))) *
    Real.exp ((b / lz) * (Real.exp (-lz) / (1 - 2 * Real.exp (-lz))))

lemma oddPrimesInBin_eq_filter (lz ls : ℝ) :
    (Finset.range (Nat.floor (Real.exp ls) + 1)).filter
        (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ Real.exp lz < (p : ℝ)) = oddPrimesInBin lz ls := by
  ext p
  simp only [oddPrimesInBin, oddPrimesIoc, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  rw [Nat.floor_lt (Real.exp_pos _).le]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h4, by omega⟩, h2, by omega⟩
  · rintro ⟨⟨h4, h1⟩, h2, h3⟩
    exact ⟨by omega, h2, by omega, h4⟩

theorem sieveVolume_ratio_le (hGRH : CitedPremises.UpstreamGRHPremise) {N : ℕ} (heven : Even N)
    (hN_pos : 0 < N) {lz ls b : ℝ} (hlz : 19 ≤ lz) (hls : lz ≤ ls) (hb : Real.log N ≤ b) :
    sieveVolume N (Real.exp ls) ≤ RVexpr lz ls b * sieveVolume N (Real.exp lz) := by
  have hZ2 : (2 : ℝ) ≤ Real.exp lz := by
    have := Real.add_one_le_exp lz; linarith
  have hsplit := sieveVolume_ratio_split heven hZ2 (Real.exp_le_exp.mpr hls)
  rw [oddPrimesInBin_eq_filter] at hsplit
  have hpos := sieveVolume_pos_of_even heven (Real.exp lz)
  have hsurv := (oddPrimeBinSurvival_bounds_sharp_of_grh hGRH hlz hls).2
  have hlog2 : Real.log 2 < lz := by
    have : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith
  have hmiss := missing_factor_analytic_bound (zs := Real.exp ls) hN_pos hlog2 hb
  simp only at hmiss
  have hsurv_nn : 0 ≤ oddPrimeBinSurvival lz ls := by
    unfold oddPrimeBinSurvival
    refine Finset.prod_nonneg fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have := (Finset.mem_filter.mp hp).2.2
      exact_mod_cast (show 3 ≤ p by omega)
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hprod : oddPrimeBinSurvival lz ls *
      (∏ p ∈ (Finset.range (Nat.floor (Real.exp ls) + 1)).filter
        (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Real.exp lz < (p : ℝ)),
        ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ RVexpr lz ls b := by
    unfold RVexpr
    exact mul_le_mul hsurv hmiss
      (Finset.prod_nonneg fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
        exact div_nonneg (by linarith) (by linarith))
      (Real.exp_pos _).le
  have hsplit' : sieveVolume N (Real.exp ls) / sieveVolume N (Real.exp lz) ≤ RVexpr lz ls b := by
    rw [hsplit]; unfold oddPrimeBinSurvival at hprod; exact hprod
  rwa [div_le_iff₀ hpos] at hsplit'

/-- `hRV` in the form used by `switched_segment_bound`: the switched list's `Vall` is
    `V_N(e^{ls})` (via `Vall_eq_sieveVolume`). -/
theorem Vall_le_RV (hGRH : CitedPremises.UpstreamGRHPremise) {N : ℕ} (heven : Even N)
    (hN_pos : 0 < N) {L : List PItem} (h : PrimeList N L) {lz ls b : ℝ}
    (hset : (L.map PItem.p).toFinset =
      (Finset.range (Nat.floor (Real.exp ls) + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N))
    (hlz : 19 ≤ lz) (hls : lz ≤ ls) (hb : Real.log N ≤ b) :
    Vall L ≤ RVexpr lz ls b * sieveVolume N (Real.exp lz) := by
  rw [Vall_eq_sieveVolume h hset]
  exact sieveVolume_ratio_le hGRH heven hN_pos hlz hls hb

end ChenRay.Switched
