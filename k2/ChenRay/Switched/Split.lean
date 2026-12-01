import ChenRay.Switched.Cover
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwDecompCore

/-!
# Principal and nonprincipal parts of a weighted triple sum

For a finite set `T` of triples `(q, r, s)` with weights `φ`, and a divisor sieve `S` whose
support is coprime to every `r s` (all sieving primes are below `y < r < s`), Dirichlet
orthogonality modulo `d` splits `Σ_t φ_t S.eval |N - qrs|` exactly into

* the principal part `Σ_t φ_t S.mainNotDvd q_t` (the `χ = 1` term: `[(qrs, d) = 1] = [q ∤ d]`), and
* the real part of `npSum = Σ_d wt d / φ(d) Σ_{χ ≠ 1} χ̄(N) Σ_t φ_t χ(qrs)`.

Public: `npSum`, `weighted_split` (equality), `weighted_split_le` (with `‖npSum‖`).
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2.FiniteSlabs BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks Finset
open scoped Classical

/-- The nonprincipal part. -/
noncomputable def npSum (N : ℕ) (S : FinDivSieve N) (T : Finset (ℕ × ℕ × ℕ))
    (φ : ℕ × ℕ × ℕ → ℝ) : ℂ :=
  ∑ d ∈ S.supp, (S.wt d : ℂ) * (1 / (Nat.totient d : ℂ)) *
    ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
      χ (N : ZMod d)⁻¹ * ∑ t ∈ T, (φ t : ℂ) * χ ((t.1 * t.2.1 * t.2.2 : ℕ) : ZMod d)

lemma coprime_iff_not_dvd_q {q r s d : ℕ} (hq : q.Prime) (hrs : Nat.Coprime (r * s) d) :
    Nat.Coprime (q * r * s) d ↔ ¬ q ∣ d := by
  rw [mul_assoc]
  constructor
  · intro hc hqd
    have h1 := Nat.dvd_gcd (dvd_mul_right q (r * s)) hqd
    rw [hc.gcd_eq_one] at h1
    exact hq.ne_one (Nat.eq_one_of_dvd_one h1)
  · intro hnd
    exact Nat.coprime_mul_iff_left.2 ⟨(hq.coprime_iff_not_dvd).2 hnd, hrs⟩

theorem weighted_split {N : ℕ} (S : FinDivSieve N) (T : Finset (ℕ × ℕ × ℕ))
    (φ : ℕ × ℕ × ℕ → ℝ) (hq : ∀ t ∈ T, t.1.Prime)
    (hrs : ∀ t ∈ T, ∀ d ∈ S.supp, Nat.Coprime (t.2.1 * t.2.2) d) :
    ∑ t ∈ T, φ t * S.eval (Int.natAbs ((N : ℤ) - ((t.1 * t.2.1 * t.2.2 : ℕ) : ℤ))) =
      ∑ t ∈ T, φ t * S.mainNotDvd t.1 + (npSum N S T φ).re := by
  set m : ℕ × ℕ × ℕ → ℕ := fun t => t.1 * t.2.1 * t.2.2
  -- pointwise identity in `ℂ`
  have hpt : ∀ t ∈ T, ∀ d ∈ S.supp,
      (φ t : ℂ) * ((S.wt d : ℂ) *
        (if d ∣ Int.natAbs ((N : ℤ) - ((m t : ℕ) : ℤ)) then (1 : ℂ) else 0)) =
      (φ t : ℂ) * ((S.wt d : ℂ) * (if t.1 ∣ d then (0 : ℂ) else 1 / (Nat.totient d : ℂ))) +
      (S.wt d : ℂ) * (1 / (Nat.totient d : ℂ)) *
        ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          χ (N : ZMod d)⁻¹ * ((φ t : ℂ) * χ ((m t : ℕ) : ZMod d)) := by
    intro t ht d hd
    have : NeZero d := ⟨(S.hpos d hd).ne'⟩
    rw [indicator_natAbs_sub_eq_char_sum_sw (m := m t) (S.hcop d hd)]
    have hci := coprime_iff_not_dvd_q (hq t ht) (hrs t ht d hd)
    have hc : (if Nat.Coprime (m t) d then (1 : ℂ) else 0) = if t.1 ∣ d then 0 else 1 := by
      by_cases h1 : t.1 ∣ d
      · rw [if_pos h1, if_neg (fun h => (hci.1 h) h1)]
      · rw [if_neg h1, if_pos (hci.2 h1)]
    rw [hc]
    have hχ : ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        χ (N : ZMod d)⁻¹ * ((φ t : ℂ) * χ ((m t : ℕ) : ZMod d)) =
        (φ t : ℂ) * ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          χ (N : ZMod d)⁻¹ * χ ((m t : ℕ) : ZMod d) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun χ _ => by ring
    rw [hχ]
    split_ifs <;> ring
  have hC : (((∑ t ∈ T, φ t * S.eval (Int.natAbs ((N : ℤ) - ((m t : ℕ) : ℤ)))) : ℝ) : ℂ) =
      (((∑ t ∈ T, φ t * S.mainNotDvd t.1) : ℝ) : ℂ) + npSum N S T φ := by
    unfold FinDivSieve.eval FinDivSieve.mainNotDvd npSum totientInv
    push_cast
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun d hd => by
      have := hpt t ht d hd
      simp only [apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_one, Complex.ofReal_zero,
        Complex.ofReal_div, Complex.ofReal_natCast] at this ⊢
      exact this]
    simp only [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> push_cast <;> ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      simp [m]
  have := congrArg Complex.re hC
  rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at this
  exact this

theorem weighted_split_le {N : ℕ} (S : FinDivSieve N) (T : Finset (ℕ × ℕ × ℕ))
    (φ : ℕ × ℕ × ℕ → ℝ) (hq : ∀ t ∈ T, t.1.Prime)
    (hrs : ∀ t ∈ T, ∀ d ∈ S.supp, Nat.Coprime (t.2.1 * t.2.2) d) :
    ∑ t ∈ T, φ t * S.eval (Int.natAbs ((N : ℤ) - ((t.1 * t.2.1 * t.2.2 : ℕ) : ℤ))) ≤
      ∑ t ∈ T, φ t * S.mainNotDvd t.1 + ‖npSum N S T φ‖ := by
  rw [weighted_split S T φ hq hrs]
  exact add_le_add le_rfl (Complex.re_le_norm _)

/-- Sieve support primes lie below `zs ≤ Y`, so they are coprime to `r s` with `Y < r < s`. -/
lemma coprime_rs {N : ℕ} {zs Y : ℝ} {S : FinDivSieve N} (hpr : S.primesIn (allOddSievePrimes N zs))
    (hzsY : zs ≤ Y) {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hYr : Y < (r : ℝ)) (hrs : r < s) :
    ∀ d ∈ S.supp, Nat.Coprime (r * s) d := by
  intro d hd
  refine Nat.coprime_of_dvd fun p hp hpm hpd => ?_
  have hpP := Finset.mem_filter.1 (hpr d hd p hp hpd)
  have hple : p ≤ Nat.floor zs := (Finset.mem_Ioc.1 hpP.1).2
  have hz0 : 0 ≤ zs := le_trans zero_le_one
    (Nat.floor_pos.1 (lt_of_lt_of_le (by have := hp.two_le; omega) hple))
  have hpY : (p : ℝ) ≤ Y := ((Nat.cast_le.2 hple).trans (Nat.floor_le hz0)).trans hzsY
  rcases (Nat.Prime.dvd_mul hp).1 hpm with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hp hr).1 h; subst this; linarith
  · have := (Nat.prime_dvd_prime_iff_eq hp hs).1 h; subst this
    have : (r : ℝ) < p := by exact_mod_cast hrs
    linarith

/-- The sieve majorant with weights raised to `φ₁`, `φ₀`, split into principal and nonprincipal
parts. -/
theorem sieveTripleSum_le_split {N : ℕ} {Z Y zs : ℝ} {S : FinDivSieve N}
    (hS : UpperFor N zs S) (hpr : S.primesIn (allOddSievePrimes N zs)) (hzsY : zs ≤ Y)
    (φ₁ φ₀ : ℕ × ℕ × ℕ → ℝ)
    (h₁ : ∀ t ∈ oneMedTriples N Z Y, primeShiftWeight .linear N (N - t.1 * t.2.1 * t.2.2) ≤ φ₁ t)
    (h₀ : ∀ t ∈ zeroMedTriples N Y, primeShiftWeight .linear N (N - t.1 * t.2.1 * t.2.2) ≤ φ₀ t) :
    sieveTripleSum N Z Y S ≤
      (1 / 2 : ℝ) * (∑ t ∈ oneMedTriples N Z Y, φ₁ t * S.mainNotDvd t.1 +
          ‖npSum N S (oneMedTriples N Z Y) φ₁‖) +
        (∑ t ∈ zeroMedTriples N Y, φ₀ t * S.mainNotDvd t.1 + ‖npSum N S (zeroMedTriples N Y) φ₀‖) := by
  have habs : ∀ m : ℕ, m < N → Int.natAbs ((N : ℤ) - (m : ℤ)) = N - m := fun m hm => by omega
  have e1 : ∀ T : Finset (ℕ × ℕ × ℕ), (∀ t ∈ T, t.1 * t.2.1 * t.2.2 < N) → ∀ φ : ℕ × ℕ × ℕ → ℝ,
      ∑ t ∈ T, φ t * S.eval (N - t.1 * t.2.1 * t.2.2) =
        ∑ t ∈ T, φ t * S.eval (Int.natAbs ((N : ℤ) - ((t.1 * t.2.1 * t.2.2 : ℕ) : ℤ))) :=
    fun T hT φ => Finset.sum_congr rfl fun t ht => by rw [habs _ (hT t ht)]
  have hone : ∑ t ∈ oneMedTriples N Z Y,
      primeShiftWeight .linear N (N - t.1 * t.2.1 * t.2.2) * S.eval (N - t.1 * t.2.1 * t.2.2) ≤
      ∑ t ∈ oneMedTriples N Z Y, φ₁ t * S.mainNotDvd t.1 + ‖npSum N S (oneMedTriples N Z Y) φ₁‖ := by
    refine le_trans (Finset.sum_le_sum fun t ht =>
      mul_le_mul_of_nonneg_right (h₁ t ht) (hS.eval_nonneg _)) ?_
    rw [e1 _ (fun t ht => (mem_oneMedTriples_iff.1 ht).2.2.2.2.2.2.2.2.2.2.1)]
    refine weighted_split_le S _ φ₁ (fun t ht => (mem_oneMedTriples_iff.1 ht).1) fun t ht => ?_
    have h := mem_oneMedTriples_iff.1 ht
    exact coprime_rs hpr hzsY h.2.1 h.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
  have hzero : ∑ t ∈ zeroMedTriples N Y,
      primeShiftWeight .linear N (N - t.1 * t.2.1 * t.2.2) * S.eval (N - t.1 * t.2.1 * t.2.2) ≤
      ∑ t ∈ zeroMedTriples N Y, φ₀ t * S.mainNotDvd t.1 + ‖npSum N S (zeroMedTriples N Y) φ₀‖ := by
    refine le_trans (Finset.sum_le_sum fun t ht =>
      mul_le_mul_of_nonneg_right (h₀ t ht) (hS.eval_nonneg _)) ?_
    rw [e1 _ (fun t ht => (mem_zeroMedTriples_iff.1 ht).2.2.2.2.2.2.2.2.2.1)]
    refine weighted_split_le S _ φ₀ (fun t ht => (mem_zeroMedTriples_iff.1 ht).1) fun t ht => ?_
    have h := mem_zeroMedTriples_iff.1 ht
    have hYr : Y < (t.2.1 : ℝ) := lt_trans h.2.2.2.2.2.2.1 (by exact_mod_cast h.2.2.2.2.2.2.2.1)
    exact coprime_rs hpr hzsY h.2.1 h.2.2.1 hYr h.2.2.2.2.2.2.2.2.1
  unfold sieveTripleSum
  linarith

end ChenRay.Switched
