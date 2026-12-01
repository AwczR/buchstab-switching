import BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidSound
import BuchstabSwitchingK2.FiniteSlabs.PureGRHSchoenfeld

/-!
# Prime harmonic sums over `(e^u, e^v]` with `e^{-u/2}`-rate errors (GRH)

From k2's Schoenfeld-scale bound `|ψ(x) - x| ≤ 0.0398 √x log² x` (`x ≥ e^19`, from GRH) and the
partial-summation identity `abs_sum_vonMangoldt_div_sub_log_div_le_of_psi` (any width), plus the
unit-step prime-power bound `sum_nonprime_vonMangoldt_div_le_mid` chained over unit steps:

* `invMass_le`: `Σ_{e^u<p≤e^v} 1/p ≤ log(v/u) + harmErrHi u v`,
* `invMass_ge`: `log(v/u) - harmErrLo u v ≤ Σ_{e^u<p≤e^v, p odd} 1/p`,

for `19 ≤ u ≤ v`, with

* `harmErrHi u v = 0.0398((3u+6)e^{-u/2} - (v+6)e^{-v/2}) + 6/(u e^u)`,
* `harmErrLo u v = harmErrHi u v + 0.148(e^{-u/2} - e^{-v/2}) + 2(10 + v/3)e^{-u}`.
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs Finset

noncomputable def harmErrHi (u v : ℝ) : ℝ :=
  (199 / 5000 : ℝ) * ((3 * u + 6) * Real.exp (-(u / 2)) - (v + 6) * Real.exp (-(v / 2))) +
    6 / (u * Real.exp u)

noncomputable def harmErrLo (u v : ℝ) : ℝ :=
  harmErrHi u v + (148 / 1000 : ℝ) * (Real.exp (-(u / 2)) - Real.exp (-(v / 2))) +
    2 * (10 + v / 3) * Real.exp (-u)

/-- `Λ(m)/(m log m)` summed over the non-primes of `(⌊e^u⌋, ⌊e^v⌋]`. -/
noncomputable def npVM (u v : ℝ) : ℝ :=
  ∑ m ∈ (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter (fun m => ¬ m.Prime),
    ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))

lemma npVM_split {u w v : ℝ} (huw : u ≤ w) (hwv : w ≤ v) :
    npVM u v = npVM u w + npVM w v := by
  unfold npVM
  simp only [Finset.sum_filter]
  rw [Finset.sum_Ioc_consecutive _ (Nat.floor_mono (Real.exp_le_exp.mpr huw))
    (Nat.floor_mono (Real.exp_le_exp.mpr hwv))]

lemma npVM_le_aux (n : ℕ) : ∀ u v : ℝ, 19 ≤ u → u ≤ v → v ≤ u + n →
    npVM u v ≤ (148 / 1000 : ℝ) * (Real.exp (-(u / 2)) - Real.exp (-(v / 2))) +
      2 * (10 + v / 3) * Real.exp (-u) := by
  induction n with
  | zero =>
    intro u v hu huv hv
    have h := sum_nonprime_vonMangoldt_div_le_mid hu huv (by push_cast at hv; linarith)
    have : 0 ≤ (10 + v / 3) * Real.exp (-u) := mul_nonneg (by linarith) (Real.exp_pos _).le
    unfold npVM; linarith
  | succ n ih =>
    intro u v hu huv hv
    by_cases h1 : v ≤ u + 1
    · have h := sum_nonprime_vonMangoldt_div_le_mid hu huv h1
      have : 0 ≤ (10 + v / 3) * Real.exp (-u) := mul_nonneg (by linarith) (Real.exp_pos _).le
      unfold npVM; linarith
    · push Not at h1
      have hA := sum_nonprime_vonMangoldt_div_le_mid hu (by linarith : u ≤ u + 1) le_rfl
      have hB := ih (u + 1) v (by linarith) h1.le (by push_cast at hv ⊢; linarith)
      rw [npVM_split (by linarith : u ≤ u + 1) h1.le]
      have he : Real.exp (-(u + 1)) = Real.exp (-u) * Real.exp (-1) := by
        rw [← Real.exp_add]; ring_nf
      have he1 : Real.exp (-1) ≤ 1 / 2 := by
        have := Real.exp_one_gt_d9
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
        linarith
      have hEu := Real.exp_pos (-u)
      have hk : 2 * (10 + v / 3) * Real.exp (-(u + 1)) ≤ (10 + v / 3) * Real.exp (-u) := by
        rw [he]
        have := mul_le_mul_of_nonneg_left he1 (mul_nonneg (by linarith : (0:ℝ) ≤ 2 * (10 + v / 3)) hEu.le)
        nlinarith
      have hk2 : (10 + (u + 1) / 3) * Real.exp (-u) ≤ (10 + v / 3) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right (by linarith) hEu.le
      have hA' : npVM u (u + 1) ≤ (148 / 1000 : ℝ) * (Real.exp (-(u / 2)) - Real.exp (-((u + 1) / 2))) +
          (10 + (u + 1) / 3) * Real.exp (-u) := hA
      linarith

theorem npVM_le {u v : ℝ} (hu : 19 ≤ u) (huv : u ≤ v) :
    npVM u v ≤ (148 / 1000 : ℝ) * (Real.exp (-(u / 2)) - Real.exp (-(v / 2))) +
      2 * (10 + v / 3) * Real.exp (-u) :=
  npVM_le_aux (Nat.ceil (v - u)) u v hu huv (by linarith [Nat.le_ceil (v - u)])

lemma invMass_eq_prime_vonMangoldt {u v : ℝ} (hu : 1 ≤ u) :
    oddPrimeBinInvMass u v =
      ∑ p ∈ (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt p / ((p : ℝ) * Real.log (p : ℝ)) := by
  unfold oddPrimeBinInvMass
  rw [oddPrimesInBin_eq_primesInBin_of_ge_one hu]
  unfold primesInBin primesIoc
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpr := (Finset.mem_filter.mp hp).2
  have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
  rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
  field_simp

theorem invMass_ge (hGRH : CitedPremises.UpstreamGRHPremise) {u v : ℝ} (hu : 19 ≤ u)
    (huv : u ≤ v) : Real.log (v / u) - harmErrLo u v ≤ oddPrimeBinInvMass u v := by
  have hPsi : PsiSchoenfeldBound19 := abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH
  have hsplit : ∑ m ∈ Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v)),
        ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) =
      oddPrimeBinInvMass u v + npVM u v := by
    rw [invMass_eq_prime_vonMangoldt (by linarith)]
    exact (Finset.sum_filter_add_sum_filter_not _ Nat.Prime _).symm
  have hlam := (abs_le.mp (abs_sum_vonMangoldt_div_sub_log_div_le_of_psi hPsi hu huv)).1
  have hnp := npVM_le hu huv
  unfold harmErrLo harmErrHi
  linarith

theorem invMass_le (hGRH : CitedPremises.UpstreamGRHPremise) {u v : ℝ} (hu : 19 ≤ u)
    (huv : u ≤ v) :
    ∑ p ∈ (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter Nat.Prime,
      (1 : ℝ) / (p : ℝ) ≤ Real.log (v / u) + harmErrHi u v := by
  have hPsi : PsiSchoenfeldBound19 := abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH
  have hsplit : ∑ m ∈ Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v)),
        ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) =
      oddPrimeBinInvMass u v + npVM u v := by
    rw [invMass_eq_prime_vonMangoldt (by linarith)]
    exact (Finset.sum_filter_add_sum_filter_not _ Nat.Prime _).symm
  have hlam := (abs_le.mp (abs_sum_vonMangoldt_div_sub_log_div_le_of_psi hPsi hu huv)).2
  have hnp : 0 ≤ npVM u v := Finset.sum_nonneg fun m hm => by
    have hm1 : 1 ≤ m := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega
    have : (0 : ℝ) ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have heq : oddPrimeBinInvMass u v =
      ∑ p ∈ (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) := by
    unfold oddPrimeBinInvMass
    rw [oddPrimesInBin_eq_primesInBin_of_ge_one (by linarith)]
    rfl
  unfold harmErrHi
  linarith

end ChenRay.Switched
