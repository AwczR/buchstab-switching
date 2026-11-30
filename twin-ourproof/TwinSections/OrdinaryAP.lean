import TwinSections.OrdinaryDefs
import ChenSections.UpperErrorCharacterAP
import ChenSections.UpperErrorPrimeCount

/-!
# Ordinary twin branch: prime counts and the progression `p ≡ -2 (mod d)`

Twin analogues of `ChenSections.UpperErrorPrimeCount.ordinary_card_bounds`,
`ChenSections.UpperErrorProof.progression_recenter` and
`ChenSections.UpperErrorCharacterAP.ordinary_AP_of_closed_nonprincipal`.
The residue `-2 (mod d)` is represented by the natural number `d - 2`
(coprime to `d` for odd `d ≥ 3`); the deletion cost of the shift is one prime (`2`).

Adapted from Our-Proof, *The global 1+2 Goldbach conjecture*, Shen–Li et al.,
`section-2-3-lean` (used with the authors' consent).
-/

namespace TwinSections

open Finset Real ChenSections ChenSections.UpperProduct ChenSections.UpperErrorProjection
open ChenSections.UpperErrorProof

theorem twinOrdinary_eq_erase (X : ℕ) : twinOrdinaryPrimes X = (twinFullPrimes X).erase 2 := by
  ext p
  simp only [twinOrdinaryPrimes, twinFullPrimes, mem_filter, mem_erase, mem_range]
  constructor
  · rintro ⟨h, hp, hc⟩
    refine ⟨?_, h, hp⟩
    rintro rfl
    exact absurd hc (by decide)
  · rintro ⟨h2, h, hp⟩
    refine ⟨h, hp, ?_⟩
    exact Nat.coprime_comm.mp ((Nat.prime_two.coprime_iff_not_dvd).mpr
      (fun hd => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm))

theorem twinFull_subset (X : ℕ) : twinFullPrimes X ⊆ primesAtMost (X:ℝ) := by
  intro p hp
  simp only [twinFullPrimes, primesAtMost, mem_filter, mem_range] at hp ⊢
  refine ⟨?_, hp.2⟩
  rw [Nat.floor_natCast]
  omega

theorem primesAtMost_sdiff_card (X : ℕ) :
    (primesAtMost (X:ℝ) \ twinFullPrimes X).card ≤ 3 := by
  have hs : primesAtMost (X:ℝ) \ twinFullPrimes X ⊆ {X-2, X-1, X} := by
    intro p hp
    simp only [twinFullPrimes, primesAtMost, mem_sdiff, mem_filter, mem_range] at hp
    rw [Nat.floor_natCast] at hp
    obtain ⟨⟨h1, hp1⟩, h2⟩ := hp
    have : ¬ p < X - 2 := fun h => h2 ⟨h, hp1⟩
    simp only [mem_insert, mem_singleton]
    omega
  exact (card_le_card hs).trans (card_le_three)

theorem twin_card_bounds (hpsi : UpperSupportProof.IntegratedPsiBound) (X : ℕ)
    (hL : 4600 ≤ log X) :
    X/log X ≤ ((twinOrdinaryPrimes X).card : ℝ) ∧
      ((twinOrdinaryPrimes X).card : ℝ) ≤ (1+2/log X)*X/log X := by
  have hn : X ≠ 0 := by rintro rfl; norm_num at hL
  have hN : (0:ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : 0 < log X := by linarith
  have h := UpperErrorPrimeCount.prime_count_bounds hpsi hN (by linarith)
  have hs := sqrt_above_log (X:ℝ) hN (by linarith)
  have hsq := sq_sqrt hN.le
  have hX5 : (5:ℝ) ≤ X := by nlinarith
  have h2 : 2 ∈ twinFullPrimes X := by
    simp only [twinFullPrimes, mem_filter, mem_range]
    have : (4:ℕ) < X := by exact_mod_cast (show (4:ℝ) < X by linarith)
    exact ⟨by omega, Nat.prime_two⟩
  have hcard : ((twinOrdinaryPrimes X).card : ℝ) = (twinFullPrimes X).card - 1 := by
    rw [twinOrdinary_eq_erase, card_erase_of_mem h2, Nat.cast_sub (card_pos.mpr ⟨2, h2⟩)]
    simp
  have hsub := card_le_card (twinFull_subset X)
  have hsplit := card_sdiff_add_card_eq_card (twinFull_subset X)
  have h3 := primesAtMost_sdiff_card X
  have hA : ((primesAtMost (X:ℝ)).card : ℝ) ≤ (twinFullPrimes X).card + 3 := by
    have : (primesAtMost (X:ℝ)).card ≤ (twinFullPrimes X).card + 3 := by omega
    exact_mod_cast this
  have hB : ((twinFullPrimes X).card : ℝ) ≤ (primesAtMost (X:ℝ)).card := by exact_mod_cast hsub
  -- X / L^2 is enormous
  have hbig : 4 ≤ 0.48*X/log X^2 := by
    have h1 : (10:ℝ)^22*log X^2 ≤ X := by
      have := mul_le_mul hs hs (by positivity) (sqrt_nonneg _)
      rw [Real.mul_self_sqrt hN.le] at this
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (log X)]
  constructor
  · rw [hcard]; linarith [h.1]
  · rw [hcard]
    have : X/log X + 1.28*X/log X^2 ≤ (1+2/log X)*X/log X := by
      field_simp
      nlinarith
    linarith [h.2]

theorem twin_modEq_iff {d p : ℕ} (hd : 2 ≤ d) : Nat.ModEq d (p*1) (d-2) ↔ d ∣ p + 2 := by
  rw [mul_one, Nat.modEq_iff_dvd, Nat.cast_sub hd]
  rw [show ((d:ℤ) - (2:ℕ) - p) = (d:ℤ) - ((p+2 : ℕ):ℤ) by push_cast; ring]
  rw [dvd_sub_right (dvd_refl _), Int.natCast_dvd_natCast]

theorem twin_residue_coprime {d : ℕ} (hd : 3 ≤ d) (hodd : ¬ 2 ∣ d) : (d-2).Coprime d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d-2, by omega⟩
  rw [Nat.add_sub_cancel, Nat.coprime_self_add_right]
  exact ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)).symm

/-- Character bound for the twin progression among all primes `p` with `p + 2 < X`. -/
theorem twin_full_AP_character_bound (X d : ℕ) [NeZero d] (hd : 3 ≤ d) (hodd : ¬ 2 ∣ d)
    {E : ℝ} (hE : 0 ≤ E)
    (hχ : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖characterColumn (twinFullPrimes X) χ‖ ≤ E) :
    |(((twinFullPrimes X).filter (fun p => d ∣ p + 2)).card : ℝ) -
      ((twinFullPrimes X).filter (fun p => p.Coprime d)).card / (d.totient : ℝ)| ≤ E := by
  have h := rectangle_nonprincipal (twinFullPrimes X) {1} (d-2) d (twin_residue_coprime hd hodd)
  have hpairs : congruentPairs (twinFullPrimes X) {1} (d-2) d =
      ((twinFullPrimes X).filter (fun p => d ∣ p + 2)) ×ˢ {1} := by
    ext ⟨p, n⟩
    simp only [congruentPairs, mem_filter, mem_product, mem_singleton]
    constructor
    · rintro ⟨⟨hp, rfl⟩, hm⟩
      exact ⟨⟨hp, (twin_modEq_iff (by omega)).mp hm⟩, rfl⟩
    · rintro ⟨⟨hp, hm⟩, rfl⟩
      exact ⟨⟨hp, rfl⟩, (twin_modEq_iff (by omega)).mpr hm⟩
  rw [hpairs, card_product] at h
  have hone (χ : DirichletCharacter ℂ d) : characterColumn {1} χ = 1 := by simp [characterColumn]
  have hfilter : ({1}:Finset ℕ).filter (fun n => n.Coprime d) = {1} := by simp
  simp only [hfilter, card_singleton, mul_one, hone, norm_one, Nat.cast_one] at h
  apply h.trans
  have htot : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  rw [one_div, mul_comm _ (∑ _χ ∈ _, _), ← div_eq_mul_inv, div_le_iff₀ htot]
  refine (Finset.sum_le_card_nsmul _ _ E ?_).trans ?_
  · intro χ hmem
    exact hχ χ (by rintro rfl; simp at hmem)
  rw [nsmul_eq_mul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ hE
  exact_mod_cast (card_le_univ _).trans_eq (by rw [← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d])

theorem twin_column_shift (X d : ℕ) (χ : DirichletCharacter ℂ d) :
    ‖characterColumn (twinFullPrimes X) χ‖ ≤ ‖characterColumn (primesAtMost (X:ℝ)) χ‖ + 3 := by
  have hsum : characterColumn (primesAtMost (X:ℝ)) χ =
      characterColumn (primesAtMost (X:ℝ) \ twinFullPrimes X) χ +
        characterColumn (twinFullPrimes X) χ := by
    unfold characterColumn
    rw [Finset.sum_sdiff (twinFull_subset X)]
  have hrest : ‖characterColumn (primesAtMost (X:ℝ) \ twinFullPrimes X) χ‖ ≤ 3 := by
    unfold characterColumn
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _q ∈ primesAtMost (X:ℝ) \ twinFullPrimes X, (1:ℝ) :=
        sum_le_sum (fun q _ => χ.norm_le_one _)
      _ ≤ 3 := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast primesAtMost_sdiff_card X
  have he : characterColumn (twinFullPrimes X) χ = characterColumn (primesAtMost (X:ℝ)) χ -
      characterColumn (primesAtMost (X:ℝ) \ twinFullPrimes X) χ := by
    rw [hsum]; abel
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith)

/-- The ordinary twin progression error from closed nonprincipal prime sums at `X`. -/
theorem twin_AP_of_closed_nonprincipal (X d : ℕ) [NeZero d] (hd : 3 ≤ d) (hodd : ¬ 2 ∣ d)
    (hdX : d ≤ X) (hL : 4600 ≤ log X)
    (hχ : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
        ‖characterColumn (primesAtMost (X:ℝ)) χ‖ ≤ 4.2*sqrt X*log X) :
    |((twinProgressionPrimes X d).card : ℝ) - (twinOrdinaryPrimes X).card/(d.totient : ℝ)| ≤
      4.4*sqrt X*log X := by
  have hn : X ≠ 0 := by rintro rfl; norm_num at hL
  have hN : (0:ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : 0 ≤ log X := by linarith
  have hf := twin_full_AP_character_bound X d hd hodd (E := 4.2*sqrt X*log X + 3) (by positivity)
    (fun χ hχ' => (twin_column_shift X d χ).trans (by linarith [hχ χ hχ']))
  -- the progression does not contain 2
  have hprog : (twinFullPrimes X).filter (fun p => d ∣ p + 2) = twinProgressionPrimes X d := by
    ext p
    simp only [twinProgressionPrimes, twinOrdinary_eq_erase, mem_filter, mem_erase]
    constructor
    · rintro ⟨hp, hdv⟩
      refine ⟨⟨?_, hp⟩, hdv⟩
      rintro rfl
      have := Nat.le_of_dvd (by norm_num) hdv
      interval_cases d <;> simp_all
    · rintro ⟨⟨_, hp⟩, hdv⟩
      exact ⟨hp, hdv⟩
  rw [hprog] at hf
  -- the centers
  set F := twinFullPrimes X
  set C := (F.filter (fun p => p.Coprime d)).card
  have hdel := deleted_prime_bound F (NeZero.ne d) (fun p hp => (mem_filter.mp hp).2)
  have hCle : (C:ℝ) ≤ F.card := by exact_mod_cast card_le_card (filter_subset _ _)
  have h2 : 2 ∈ F := by
    have hs := sqrt_above_log (X:ℝ) hN (by linarith)
    have hsq := sq_sqrt hN.le
    have hX5 : (5:ℝ) ≤ X := by nlinarith
    have : (4:ℕ) < X := by exact_mod_cast (show (4:ℝ) < X by linarith)
    simp only [F, twinFullPrimes, mem_filter, mem_range]
    exact ⟨by omega, Nat.prime_two⟩
  have hord : ((twinOrdinaryPrimes X).card : ℝ) = F.card - 1 := by
    rw [twinOrdinary_eq_erase, card_erase_of_mem h2, Nat.cast_sub (card_pos.mpr ⟨2, h2⟩)]
    simp
  have hphi : (2:ℝ) ≤ d.totient := by
    have hh := Nat.totient_pos.mpr (show 0 < d by omega)
    have hne : d.totient ≠ 1 := by
      intro hh; rcases Nat.totient_eq_one_iff.mp hh with hh|hh <;> omega
    exact_mod_cast (show 2 ≤ d.totient by omega)
  have htot : (0:ℝ) < d.totient := by linarith
  have hlogd : log d ≤ log X := log_le_log (by exact_mod_cast NeZero.pos d) (by exact_mod_cast hdX)
  have hω := (primeFactors_card_le d (NeZero.ne d)).trans
    (mul_le_mul_of_nonneg_left hlogd (by norm_num : (0:ℝ) ≤ 2))
  have hcen : |(C:ℝ)/d.totient - (twinOrdinaryPrimes X).card/d.totient| ≤ (2*log X + 1)/2 := by
    rw [← sub_div, abs_div, abs_of_pos htot, hord]
    have : |(C:ℝ) - (F.card - 1)| ≤ 2*log X + 1 := by
      rw [abs_le]; constructor <;> linarith
    exact (div_le_div_of_nonneg_right this htot.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hphi)
  have hs := sqrt_above_log (X:ℝ) hN (by linarith)
  have hb := mul_le_mul_of_nonneg_right (show 1000 ≤ sqrt X by linarith) hlog
  have htri := abs_sub_le ((twinProgressionPrimes X d).card : ℝ) ((C:ℝ)/d.totient)
    ((twinOrdinaryPrimes X).card/d.totient)
  linarith

end TwinSections
