import TwinSections.OrdinaryDefs

/-!
# Ordinary twin branch: divisor columns and the finite first subtraction

Twin analogue of `ChenSections.UpperBranchProof` and the ordinary part of
`ChenSections.UpperBranchWeights`: the bijection `p ↦ p + 2` between sifted
progression primes and twin survivors, the divisor-column expansion with test
`d ∣ p + 2`, and the finite ordinary difference.

Adapted from Our-Proof, *The global 1+2 Goldbach conjecture*, Shen–Li et al.,
`section-2-3-lean` (used with the authors' consent).
-/

namespace TwinSections

open Finset Real ChenSections ChenSections.UpperBranchProof ChenSections.UpperBranchWeights
open ChenSections.UpperSupport
open scoped Classical

theorem odd_of_coprime_two {n : ℕ} (h : n.Coprime 2) : ¬ 2 ∣ n := by
  intro h2
  have := Nat.dvd_gcd h2 (dvd_refl 2)
  rw [Nat.Coprime.gcd_eq_one h] at this
  omega

theorem mem_twinOrdinaryPrimes {X p : ℕ} :
    p ∈ twinOrdinaryPrimes X ↔ p.Prime ∧ ¬ 2 ∣ p ∧ p + 2 < X := by
  simp only [twinOrdinaryPrimes, mem_filter, mem_range]
  constructor
  · rintro ⟨h, hp, hc⟩
    exact ⟨hp, odd_of_coprime_two hc, by omega⟩
  · rintro ⟨hp, hc, h⟩
    exact ⟨by omega, hp, (Nat.coprime_comm.mp ((Nat.prime_two.coprime_iff_not_dvd).mpr hc))⟩

theorem twin_survivor_criterion {X p : ℕ} (hp : p ∈ twinOrdinaryPrimes X) (z : ℝ) :
    p + 2 ∈ twinSurvivors X z ↔ survives (twinSievePrimes X z) (p + 2) := by
  obtain ⟨hpr, hodd, hX⟩ := mem_twinOrdinaryPrimes.mp hp
  have hm2 : ¬ 2 ∣ p + 2 := by omega
  have hcop : (p + 2).Coprime 2 :=
    Nat.coprime_comm.mp ((Nat.prime_two.coprime_iff_not_dvd).mpr hm2)
  simp only [twinSurvivors, mem_filter, mem_Ioo, Nat.add_sub_cancel]
  constructor
  · rintro ⟨_, _, _, h⟩ q hq hd
    obtain ⟨_, hqp, hlt, _⟩ := mem_filter.mp hq
    exact (not_lt_of_ge (h q (Nat.mem_primeFactors.mpr ⟨hqp, hd, by omega⟩))) hlt
  · intro h
    refine ⟨⟨by omega, hX⟩, hpr, hcop, ?_⟩
    intro q hq
    by_contra! hlt
    have hdiv := Nat.dvd_of_mem_primeFactors hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqle := Nat.le_of_dvd (by omega) hdiv
    have hq2 : ¬ q ∣ 2 := by
      intro h2
      have := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h2
      subst this
      exact hm2 hdiv
    exact h q (mem_filter.mpr ⟨mem_range.mpr (by omega), hqp, hlt, hq2⟩) hdiv

/-- The bijection `p ↦ p + 2`. -/
theorem twin_sifted_card (X q : ℕ) (z : ℝ) :
    (twinSiftedProgression X q z).card =
      ((twinSurvivors X z).filter (fun m => q ∣ m)).card := by
  apply Finset.card_bij (fun p _ => p + 2)
  · intro p hp
    obtain ⟨hprog, hs⟩ := mem_filter.mp hp
    obtain ⟨hord, hq⟩ := mem_filter.mp hprog
    exact mem_filter.mpr ⟨(twin_survivor_criterion hord z).2 hs, hq⟩
  · intro p _ p' _ h
    omega
  · intro m hm
    obtain ⟨hs, hd⟩ := mem_filter.mp hm
    obtain ⟨hIoo, hpr, hcop, _⟩ := mem_filter.mp hs
    obtain ⟨_, hmX⟩ := mem_Ioo.mp hIoo
    have h2 := hpr.two_le
    have hback : m - 2 + 2 = m := by omega
    have hodd : ¬ 2 ∣ m - 2 := by
      intro h
      apply odd_of_coprime_two hcop
      rw [← hback]
      exact Nat.dvd_add h (dvd_refl 2)
    have hord : m - 2 ∈ twinOrdinaryPrimes X :=
      mem_twinOrdinaryPrimes.mpr ⟨hpr, hodd, by omega⟩
    refine ⟨m - 2, mem_filter.mpr ⟨mem_filter.mpr ⟨hord, by rwa [hback]⟩, ?_⟩, hback⟩
    exact (twin_survivor_criterion hord z).1 (by rwa [hback])

theorem twinProgressionPrimes_one (X : ℕ) :
    twinProgressionPrimes X 1 = twinOrdinaryPrimes X := by
  simp [twinProgressionPrimes]

theorem twin_ordinary_column (X q d : ℕ) (hcop : q.Coprime d) :
    column (twinProgressionPrimes X q) (fun p m => m ∣ p + 2) d =
      ((twinProgressionPrimes X (q*d)).card : ℝ) := by
  unfold column twinProgressionPrimes
  apply congrArg (fun S : Finset ℕ => (S.card : ℝ))
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hp, hq⟩, hd⟩
    exact ⟨hp, hcop.mul_dvd_of_dvd_of_dvd hq hd⟩
  · rintro ⟨hp, hprod⟩
    exact ⟨⟨hp, (dvd_mul_right q d).trans hprod⟩, (dvd_mul_left d q).trans hprod⟩

private theorem twin_sum_keep (X q : ℕ) (z : ℝ) :
    (∑ p ∈ twinProgressionPrimes X q,
      if survives (twinSievePrimes X z) (p + 2) then (1:ℝ) else 0) =
    (twinSiftedProgression X q z).card := by
  rw [← Finset.sum_filter]
  simp [twinSiftedProgression]

theorem twin_expansion_error (X q : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (B : ℝ)
    (hcop : ∀ d ∈ D, q.Coprime d) (hb : 0 ≤ B) (hw : ∀ d ∈ D, |w d| ≤ 1)
    (hap : ∀ d ∈ D, |((twinProgressionPrimes X (q*d)).card : ℝ) -
        ((twinOrdinaryPrimes X).card : ℝ)/(Nat.totient (q*d) : ℝ)| ≤ B) :
    |(∑ p ∈ twinProgressionPrimes X q, divisorWeight D w (fun d => d ∣ p + 2)) -
      ((twinOrdinaryPrimes X).card : ℝ)/(Nat.totient q : ℝ) *
        (∑ d ∈ D, w d / (Nat.totient d : ℝ))| ≤ D.card*B := by
  have hexp : (∑ p ∈ twinProgressionPrimes X q, divisorWeight D w (fun d => d ∣ p + 2)) =
      ∑ d ∈ D, w d * ((twinProgressionPrimes X (q*d)).card : ℝ) := by
    rw [sum_of_divisor_columns (twinProgressionPrimes X q) (fun p m => m ∣ p + 2)]
    exact Finset.sum_congr rfl fun d hd => by rw [twin_ordinary_column X q d (hcop d hd)]
  have hcen : (∑ d ∈ D, w d * (((twinOrdinaryPrimes X).card : ℝ)/(Nat.totient (q*d) : ℝ))) =
      ((twinOrdinaryPrimes X).card : ℝ)/(Nat.totient q : ℝ) *
        (∑ d ∈ D, w d / (Nat.totient d : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [density_column q d (hcop d hd)]
    ring
  rw [hexp, ← hcen]
  exact centered_column_error _ _ _ _ _ hb hw hap

/-- The finite ordinary difference of the twin sieve, from arbitrary valid rows. -/
theorem twin_ordinary_difference (X H : ℕ) (z y B : ℝ) (R : DivisorRow) (T : ℕ → DivisorRow)
    (hb : 0 ≤ B) (hR : R.bounded) (hT : ∀ q ∈ twinOuterPrimes X z y, (T q).bounded)
    (hRsup : ∀ d ∈ R.divisors, d ∈ Icc 1 H ∧ d.Coprime 2)
    (hTsup : ∀ q ∈ twinOuterPrimes X z y, ∀ d ∈ (T q).divisors,
      q*d ∈ Icc 1 H ∧ (q*d).Coprime 2 ∧ q.Coprime d ∧
      ∀ p, p.Prime → p ∣ d → (p:ℝ) < z)
    (hap : ∀ d ∈ Icc 1 H, d.Coprime 2 →
      |((twinProgressionPrimes X d).card : ℝ) -
        ((twinOrdinaryPrimes X).card : ℝ)/(Nat.totient d : ℝ)| ≤ B)
    (hlo : ∀ p ∈ twinOrdinaryPrimes X, R.value (p + 2) ≤
        if survives (twinSievePrimes X z) (p + 2) then (1:ℝ) else 0)
    (hup : ∀ q ∈ twinOuterPrimes X z y, ∀ p ∈ twinProgressionPrimes X q,
      (if survives (twinSievePrimes X z) (p + 2) then (1:ℝ) else 0) ≤ (T q).value (p + 2)) :
    ((twinOrdinaryPrimes X).card : ℝ)*R.mass -
      (∑ q ∈ twinOuterPrimes X z y,
        (((twinOrdinaryPrimes X).card : ℝ)/(q.totient : ℝ))*(T q).mass)/2 -
      (3/2)*(H:ℝ)*B ≤
      ((twinSurvivors X z).card : ℝ) -
      (∑ q ∈ mediumPrimes X z y, (((twinSurvivors X z).filter (fun m => q ∣ m)).card : ℝ))/2 := by
  -- lower row
  have hlow : ((twinOrdinaryPrimes X).card : ℝ)*R.mass - R.divisors.card*B ≤
      (twinSurvivors X z).card := by
    have he := (abs_le.mp (twin_expansion_error X 1 R.divisors R.coefficient B
      (fun _ _ => Nat.coprime_one_left _) hb hR
      (fun d hd => by simpa only [one_mul] using hap _ (hRsup _ hd).1 (hRsup _ hd).2))).1
    have hs := Finset.sum_le_sum (f := fun p => divisorWeight R.divisors R.coefficient (fun d => d ∣ p + 2))
      (g := fun p => if survives (twinSievePrimes X z) (p + 2) then (1:ℝ) else 0)
      (s := twinProgressionPrimes X 1)
      (fun p hp => by
        rw [twinProgressionPrimes_one] at hp
        exact hlo p hp)
    rw [twin_sum_keep, twin_sifted_card] at hs
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_dvd, filter_true_of_mem,
      implies_true] at he hs
    unfold DivisorRow.mass
    linarith
  have hupper (q : ℕ) (hq : q ∈ twinOuterPrimes X z y) :
      ((twinSiftedProgression X q z).card : ℝ) ≤
        ((twinOrdinaryPrimes X).card : ℝ)/(Nat.totient q : ℝ) * (T q).mass +
          (T q).divisors.card*B := by
    have he := (abs_le.mp (twin_expansion_error X q (T q).divisors (T q).coefficient B
      (fun d hd => (hTsup q hq d hd).2.2.1) hb (hT _ hq)
      (fun d hd => hap _ (hTsup q hq d hd).1 (hTsup q hq d hd).2.1))).2
    have hs := Finset.sum_le_sum (hup q hq)
    rw [twin_sum_keep] at hs
    unfold DivisorRow.mass
    unfold DivisorRow.value at hs
    linarith
  have hcounts : (∑ q ∈ twinOuterPrimes X z y, (T q).divisors.card) ≤ H :=
    count_distinct_outer_moduli _ _ H z
      (fun q hq => by
        obtain ⟨_, hp, hz, _⟩ := mem_filter.mp (mem_filter.mp hq).1
        exact ⟨hp, hz⟩)
      (fun q hq d hd => (hTsup q hq d hd).2.2.2)
      (fun q hq d hd => mem_Icc.mp (hTsup q hq d hd).1)
  have hcounts' := Nat.cast_le (α := ℝ) |>.mpr hcounts
  push_cast at hcounts'
  have hRcount : R.divisors.card ≤ H := by
    simpa [Nat.card_Icc] using
      Finset.card_le_card (show R.divisors ⊆ Icc 1 H from fun d hd => (hRsup _ hd).1)
  have hRcount' : (R.divisors.card : ℝ) ≤ H := by exact_mod_cast hRcount
  have hU := Finset.sum_le_sum hupper
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hU
  have houter : (∑ q ∈ mediumPrimes X z y,
      (((twinSurvivors X z).filter (fun m => q ∣ m)).card : ℝ)) =
      ∑ q ∈ twinOuterPrimes X z y, ((twinSiftedProgression X q z).card : ℝ) := by
    simp_rw [twin_sifted_card]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hn
    have hprime := (mem_filter.mp hq).2.1
    have hdiv : q ∣ 2 := by
      by_contra h; exact hn (mem_filter.mpr ⟨hq, h⟩)
    have hq2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hdiv
    subst hq2
    have : (twinSurvivors X z).filter (fun m => 2 ∣ m) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨hs, hd⟩ := mem_filter.mp hm
      exact odd_of_coprime_two (mem_filter.mp hs).2.2.1 hd
    simp [this]
  rw [houter]
  linarith only [hlow, hU, mul_le_mul_of_nonneg_right hcounts' hb,
     mul_le_mul_of_nonneg_right hRcount' hb]

end TwinSections
