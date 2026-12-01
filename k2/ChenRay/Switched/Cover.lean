import ChenRay.Switched.DivSieve
import BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore

/-!
# Switched triples majorised by an upper sieve

For any `FinDivSieve` `S` that is an upper sieve for the odd primes `≤ z_s` coprime to `N`
(for instance `toSieve` of the switched items), the switched triple sum splits into the
endpoint part `N - qrs ≤ z_s` (bounded by k2's `groupEndpointSum_le`) and a sieved part
majorised by `S.eval (N - qrs)`:

* `switched_le_sieveSum`:
  `switchedTripleSum .linear N Z Y ≤ endCoeff · X V + sieveTripleSum N Z Y S`,
  `endCoeff = (2 b / v) e^{log z_s - a}`.
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2.FiniteSlabs Finset

/-- Weighted triple sum against the sieve `S`, one-medium triples with weight `1/2`. -/
noncomputable def sieveTripleSum (N : ℕ) (Z Y : ℝ) (S : FinDivSieve N) : ℝ :=
  (1 / 2 : ℝ) * ∑ t ∈ oneMedTriples N Z Y,
      primeShiftWeight .linear N (N - t.1 * t.2.1 * t.2.2) * S.eval (N - t.1 * t.2.1 * t.2.2) +
    ∑ t ∈ zeroMedTriples N Y,
      primeShiftWeight .linear N (N - t.1 * t.2.1 * t.2.2) * S.eval (N - t.1 * t.2.1 * t.2.2)

/-- Upper sieve for the odd primes `≤ zs` coprime to `N`. -/
def UpperFor (N : ℕ) (zs : ℝ) (S : FinDivSieve N) : Prop :=
  ∀ n, (if ∀ p ∈ allOddSievePrimes N zs, ¬ p ∣ n then (1 : ℝ) else 0) ≤ S.eval n

lemma UpperFor.eval_nonneg {N : ℕ} {zs : ℝ} {S : FinDivSieve N} (h : UpperFor N zs S) (n : ℕ) :
    0 ≤ S.eval n := le_trans (by split_ifs <;> norm_num) (h n)

/-- A prime `p > zs` is free of the sieving primes. -/
lemma UpperFor.one_le {N : ℕ} {zs : ℝ} {S : FinDivSieve N} (h : UpperFor N zs S) {p : ℕ}
    (hp : p.Prime) (hzs : zs < (p : ℝ)) : 1 ≤ S.eval p := by
  refine le_trans (le_of_eq ?_) (h p)
  rw [if_pos]
  intro r hr hrp
  have hr' := Finset.mem_filter.1 hr
  have hrle : r ≤ Nat.floor zs := (Finset.mem_Ioc.1 hr'.1).2
  have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hr'.2.1 hp).1 hrp
  subst hreq
  have hpos : 0 < Nat.floor zs := lt_of_lt_of_le (by have := hr'.2.1.two_le; omega) hrle
  have hz0 : 0 ≤ zs := le_trans zero_le_one (Nat.floor_pos.1 hpos)
  have : (r : ℝ) ≤ zs := (Nat.cast_le.2 hrle).trans (Nat.floor_le hz0)
  linarith

/-- The switched triple sum is at most the endpoint fee plus the sieve majorant. -/
theorem switched_le_sieveSum {N : ℕ} (heven : Even N) (hN_pos : 0 < N)
    {Z Y logZs a b v : ℝ} (hZY : Z ≤ Y)
    (hlo : a ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ b)
    (hv_pos : 0 < v) (hv : v ≤ sieveVolume N Z)
    {S : FinDivSieve N} (hS : UpperFor N (Real.exp logZs) S) :
    switchedTripleSum .linear N Z Y ≤
      ((2 * b / v) * Real.exp (logZs - a)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) +
        sieveTripleSum N Z Y S := by
  set zs := Real.exp logZs
  have hend := groupEndpointSum_le .linear heven hN_pos (Z := Z) (Y := Y) (Qlo := Z) (Qhi := Y)
    (logZs := logZs) true hlo hhi hv_pos hv
  simp only at hend
  rw [← modeVolumeX_eq_weightNormalizer] at hend
  have hall : oneMedTriplesIn N Z Y Z Y = oneMedTriples N Z Y := by
    unfold oneMedTriplesIn
    refine Finset.filter_true_of_mem fun t ht => ?_
    have := (mem_oneMedTriples_iff.1 ht)
    exact ⟨this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1⟩
  have hsplit := groupTripleSum_eq_endpoint_add_sieved .linear N Z Y Z Y zs true
  have htot : switchedTripleSum .linear N Z Y = groupTripleSum .linear N Z Y Z Y true := by
    rw [switchedTripleSum_eq_triple_sum .linear N hZY, groupTripleSum, hall]; simp
  -- the sieved part
  have hw : ∀ t ∈ oneMedTriples N Z Y ∪ zeroMedTriples N Y,
      0 ≤ primeShiftWeight .linear N (N - t.1 * t.2.1 * t.2.2) := fun t _ => by
    by_cases h0 : N - t.1 * t.2.1 * t.2.2 = 0
    · simp [primeShiftWeight, h0]
    · exact primeShiftWeight_nonneg .linear (Nat.one_le_iff_ne_zero.2 h0) (Nat.sub_le _ _)
  have key : ∀ T : Finset (ℕ × ℕ × ℕ),
      (∀ t ∈ T, 0 ≤ primeShiftWeight .linear N (N - t.1 * t.2.1 * t.2.2)) →
      (∀ t ∈ T, (N - t.1 * t.2.1 * t.2.2).Prime) →
      ∑ t ∈ T.filter (fun t => zs < ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)),
          primeShiftWeight .linear N (N - t.1 * t.2.1 * t.2.2) ≤
        ∑ t ∈ T, primeShiftWeight .linear N (N - t.1 * t.2.1 * t.2.2) *
          S.eval (N - t.1 * t.2.1 * t.2.2) := by
    intro T hT hpr
    calc _ ≤ ∑ t ∈ T.filter (fun t => zs < ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)),
          primeShiftWeight .linear N (N - t.1 * t.2.1 * t.2.2) * S.eval (N - t.1 * t.2.1 * t.2.2) :=
          Finset.sum_le_sum fun t ht => by
            have ht' := Finset.mem_filter.1 ht
            exact le_mul_of_one_le_right (hT t ht'.1) (hS.one_le (hpr t ht'.1) ht'.2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun t ht _ => mul_nonneg (hT t ht) (hS.eval_nonneg _)
  have h1 := key (oneMedTriples N Z Y) (fun t ht => hw t (Finset.mem_union_left _ ht))
    (fun t ht => by have := mem_oneMedTriples_iff.1 ht; tauto)
  have h0 := key (zeroMedTriples N Y) (fun t ht => hw t (Finset.mem_union_right _ ht))
    (fun t ht => by have := mem_zeroMedTriples_iff.1 ht; tauto)
  have hsv : groupSievedSum .linear N Z Y Z Y zs true ≤ sieveTripleSum N Z Y S := by
    unfold groupSievedSum sieveTripleSum
    rw [hall]; simp only [if_true]
    linarith
  rw [htot, hsplit]
  linarith

/-- The expanded switched sieve is an upper sieve for the primes `≤ zs`. -/
theorem toSieve_upperFor {L : List ChenRay.Rosser.PItem} {N : ℕ} (h : PrimeList N L)
    (hP : ChenRay.Rosser.Prob L) (k : ℤ) {zs : ℝ} (hz : ∀ y ∈ L, (y.p : ℝ) ≤ zs) :
    UpperFor N zs (toSieve h k) := by
  refine toSieve_upper h hP k (fun y hy => ?_)
  refine Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by have := h.three y hy; omega,
    Nat.le_floor (hz y hy)⟩, h.prime y hy, h.ndvd y hy⟩

end ChenRay.Switched
