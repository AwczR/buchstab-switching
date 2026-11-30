import TwinSections.SupportDefs

/-!
# The twin Chen sieve inequality

Twin-prime version of the finite Chen sieve inequality (tail-chen) of
`ChenSections.UpperSupport` (lines 130–490 there).  The sequence is `m = p + 2`
for odd primes `p` with `p + 2 < X`; the `N`-free combinatorics
(`at_most_two_large_factors`, `switched_triple`, `nonsquarefree_survivor_count`,
`divisor_double_count`, `tail_cutoffs`) is imported unchanged.

Adapted from Our-Proof, *The global 1+2 Goldbach conjecture*, Shen–Li et al.,
`section-2-3-lean` (used with the authors' consent).
-/

namespace TwinSections

open scoped BigOperators
open ChenSections.UpperSupport

theorem mem_twinSurvivors (X m : ℕ) (z : ℝ) :
    m ∈ twinSurvivors X z ↔ (0 < m ∧ m < X) ∧ (m - 2).Prime ∧ m.Coprime 2 ∧
      ∀ p ∈ m.primeFactors, z ≤ (p : ℝ) := by
  classical
  simp [twinSurvivors]

theorem mem_twinSwitchedTriples_support (X : ℕ) (z y : ℝ) (t : ℕ × ℕ × ℕ) :
    t ∈ twinSwitchedTriples X z y ↔
      t ∈ (Finset.range X) ×ˢ ((Finset.range X) ×ˢ (Finset.range X)) ∧
      (t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ z ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < y ∧
      y ≤ (t.2.1 : ℝ) ∧ t.2.1 ≤ t.2.2 ∧ t.1*t.2.1*t.2.2 < X ∧
      (t.1*t.2.1*t.2.2).Coprime 2 ∧
      ∀ p ∈ (t.1*t.2.1*t.2.2 - 2).primeFactors, p ∣ 2 ∨ y ≤ (p : ℝ)) := by
  unfold twinSwitchedTriples
  simp only [Finset.mem_filter]

/-- Switched survivors inject (with multiplicity) into the switched triples. -/
theorem twin_switched_survivor_count (X : ℕ) (z y : ℝ) (hy : 1 ≤ y)
    (hcube : (X : ℝ) ≤ y ^ 3) (survivors : Finset ℕ)
    (hinterval : ∀ m ∈ survivors, 0 < m ∧ m < X)
    (hprime : ∀ m ∈ survivors, (m - 2).Prime)
    (hcoprime : ∀ m ∈ survivors, m.Coprime 2)
    (hsift : ∀ m ∈ survivors, ∀ p ∈ m.primeFactors, z ≤ (p : ℝ))
    (hspecial : ∀ m ∈ survivors, Squarefree m ∧ 3 ≤ m.primeFactors.card ∧
      (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card = 1 ∧ y ≤ (↑(m - 2) : ℝ)) :
    survivors.card ≤ (twinSwitchedTriples X z y).card := by
  classical
  have hcover : survivors ⊆ (twinSwitchedTriples X z y).image
      (fun t => t.1*t.2.1*t.2.2) := by
    intro m hm
    have hmI := hinterval m hm
    obtain ⟨hsq, hthree, hone, hpbig⟩ := hspecial m hm
    have hmreal : (m : ℝ) < y^3 := lt_of_lt_of_le (by exact_mod_cast hmI.2) hcube
    obtain ⟨q,r,s,hq,hr,hs,hzq,hqy,hyr,hrs,hprod⟩ :=
      switched_triple m z y hsq hy hmreal hthree (hsift m hm) hone
    have hqN : q < X := lt_of_le_of_lt (Nat.le_of_dvd hmI.1
      (show q ∣ m from ⟨r*s, by rw [hprod]; ring⟩)) hmI.2
    have hrN : r < X := lt_of_le_of_lt (Nat.le_of_dvd hmI.1
      (show r ∣ m from ⟨q*s, by rw [hprod]; ring⟩)) hmI.2
    have hsN : s < X := lt_of_le_of_lt (Nat.le_of_dvd hmI.1
      (show s ∣ m by simp [hprod])) hmI.2
    refine Finset.mem_image.mpr ⟨(q,r,s), ?_, hprod.symm⟩
    rw [mem_twinSwitchedTriples_support]
    refine ⟨by simp [hqN, hrN, hsN], hq, hr, hs, hzq, hqy, hyr, hrs.le, ?_, ?_, ?_⟩
    · exact hprod ▸ hmI.2
    · exact hprod ▸ hcoprime m hm
    · change ∀ p ∈ (q*r*s - 2).primeFactors, p ∣ 2 ∨ y ≤ (p : ℝ)
      rw [← hprod]
      intro p hp
      right
      have hpdiv := Nat.dvd_of_mem_primeFactors hp
      rcases (Nat.dvd_prime (hprime m hm)).mp hpdiv with h | h
      · have hh := (Nat.prime_of_mem_primeFactors hp).two_le
        omega
      · simpa [h] using hpbig
  exact (Finset.card_le_card hcover).trans Finset.card_image_le

theorem twin_small_complement_primes (y : ℝ) (hy : 0 ≤ y)
    (survivors : Finset ℕ) (hprime : ∀ m ∈ survivors, (m - 2).Prime)
    (hsmall : ∀ m ∈ survivors, (↑(m - 2) : ℝ) < y) : (survivors.card : ℝ) ≤ y := by
  have hcard : survivors.card ≤ (Finset.Icc 1 ⌊y⌋₊).card := by
    apply Finset.card_le_card_of_injOn (fun m => m - 2)
    · intro m hm
      change m - 2 ∈ Finset.Icc 1 ⌊y⌋₊
      refine Finset.mem_Icc.mpr ⟨(hprime m hm).one_le, ?_⟩
      exact Nat.le_floor (hsmall m hm).le
    · intro m hm n hn heq
      change m - 2 = n - 2 at heq
      have := (hprime m hm).two_le
      have := (hprime n hn).two_le
      omega
  simp [Nat.card_Icc] at hcard
  exact le_trans (by exact_mod_cast hcard) (Nat.floor_le hy)

/-- Summed form of (tail-chen) for any subset of the sifted twin sequence. -/
theorem twin_chen_sieve_count (X : ℕ) (z y : ℝ) (hz : 2 ≤ z) (hy : 1 ≤ y)
    (hcube : (X : ℝ) ≤ y ^ 3) (survivors : Finset ℕ)
    (hinterval : ∀ m ∈ survivors, 0 < m ∧ m < X)
    (hprime : ∀ m ∈ survivors, (m - 2).Prime)
    (hcoprime : ∀ m ∈ survivors, m.Coprime 2)
    (hsift : ∀ m ∈ survivors, ∀ p ∈ m.primeFactors, z ≤ (p : ℝ)) :
    (survivors.card : ℝ)
      - (∑ m ∈ survivors, (↑(m.primeFactors.filter
          (fun p : ℕ => (p : ℝ) < y)).card : ℝ)) / 2
      - (twinSwitchedTriples X z y).card / 2 - 2*X/z - y - 1 ≤
    (↑(survivors.filter (fun m : ℕ => 2 ≤ m ∧ Squarefree m ∧
      m.primeFactors.card ≤ 2)).card : ℝ) := by
  classical
  let small (m : ℕ) := (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card
  let good (m : ℕ) : Prop := 2 ≤ m ∧ Squarefree m ∧ m.primeFactors.card ≤ 2
  let switched (m : ℕ) : Prop := Squarefree m ∧ 3 ≤ m.primeFactors.card ∧
    small m = 1 ∧ y ≤ (↑(m - 2) : ℝ)
  have hcharge (m : ℕ) (hm : m ∈ survivors) :
      (1 : ℝ) - small m / 2 ≤
      (if good m then 1 else 0) + (if switched m then 1 else 0) / 2 +
      (if ¬ Squarefree m then 1 else 0) + (if (↑(m - 2) : ℝ) < y then 1 else 0) +
      (if m = 1 then 1 else 0) := by
    have hs0 : (0 : ℝ) ≤ small m := by positivity
    by_cases hun : m = 1
    · simp only [ite_eq_left hun]
      split_ifs <;> linarith
    by_cases hs : Squarefree m
    · by_cases htwo : m.primeFactors.card ≤ 2
      · have hg : good m := ⟨by have := (hinterval m hm).1; omega, hs, htwo⟩
        simp only [ite_eq_left hg, ite_eq_right hun, ite_eq_right (not_not_intro hs)]
        split_ifs <;> linarith
      have hmreal : (m : ℝ) < y^3 :=
        lt_of_lt_of_le (by exact_mod_cast (hinterval m hm).2) hcube
      have hlarge := at_most_two_large_factors m y hs hy hmreal
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := m.primeFactors) (fun p : ℕ => (p : ℝ) < y)
      simp only [not_lt] at hsplit
      have hsmallPos : 1 ≤ small m := by unfold small; omega
      by_cases hone : small m = 1
      · by_cases hp : (↑(m - 2) : ℝ) < y
        · simp only [hone, Nat.cast_one, ite_eq_left hp]; split_ifs <;> norm_num
        · have hsw : switched m := ⟨hs, by omega, hone, le_of_not_gt hp⟩
          simp only [hone, Nat.cast_one, ite_eq_left hsw]; split_ifs <;> norm_num
      · have htwoSmall : (2 : ℝ) ≤ small m := by
          exact_mod_cast (show 2 ≤ small m by omega)
        split_ifs <;> linarith
    · simp only [ite_eq_left hs]
      split_ifs <;> linarith
  have hi (P : ℕ → Prop) [DecidablePred P] :
      (∑ m ∈ survivors, if P m then (1:ℝ) else 0) = (survivors.filter P).card := by
    rw [← Finset.sum_filter]
    simp
  have hsum := Finset.sum_le_sum hcharge
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    hi, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  rw [hi good, hi switched] at hsum
  have hbad := nonsquarefree_survivor_count X z hz
    (survivors.filter (fun m => ¬ Squarefree m))
    (by intro m hm; have h := hinterval m (Finset.mem_filter.mp hm).1
        exact Finset.mem_Icc.mpr ⟨h.1, h.2.le⟩)
    (fun _ hm => (Finset.mem_filter.mp hm).2)
    (by intro m hm p hp hpd
        have h := (Finset.mem_filter.mp hm).1
        exact hsift m h p (Nat.mem_primeFactors.mpr ⟨hp,hpd,(hinterval m h).1.ne'⟩))
  have hsw := twin_switched_survivor_count X z y hy hcube (survivors.filter switched)
    (fun m hm => hinterval m (Finset.mem_filter.mp hm).1)
    (fun m hm => hprime m (Finset.mem_filter.mp hm).1)
    (fun m hm => hcoprime m (Finset.mem_filter.mp hm).1)
    (fun m hm => hsift m (Finset.mem_filter.mp hm).1)
    (fun _ hm => (Finset.mem_filter.mp hm).2)
  have hsw' : ((survivors.filter switched).card : ℝ) ≤
      (twinSwitchedTriples X z y).card := by exact_mod_cast hsw
  have hshort := twin_small_complement_primes y (by linarith)
    (survivors.filter (fun m => (↑(m - 2) : ℝ) < y))
    (fun m hm => hprime m (Finset.mem_filter.mp hm).1)
    (fun _ hm => (Finset.mem_filter.mp hm).2)
  have hunit : (survivors.filter (fun m => m = 1)).card ≤ 1 := by
    calc
      _ ≤ ({1} : Finset ℕ).card := Finset.card_le_card (by
        intro m hm; simpa using (Finset.mem_filter.mp hm).2)
      _ = _ := by simp
  have hunit' : (↑(survivors.filter (fun m => m = 1)).card : ℝ) ≤ 1 := by
    exact_mod_cast hunit
  change (survivors.card : ℝ) - (∑ m ∈ survivors, (small m : ℝ)) / 2 -
    (twinSwitchedTriples X z y).card / 2 - 2*X/z - y - 1 ≤ (survivors.filter good).card
  linarith only [hsum, hbad, hsw', hshort, hunit']

/-- The unnormalised twin Chen sieve bound (tail-chen) at natural length `X`. -/
theorem tail_twin (X : ℕ) (z y : ℝ) (hz : 2 ≤ z) (hy : 1 ≤ y)
    (hcube : (X : ℝ) ≤ y^3) :
    ((twinSurvivors X z).card : ℝ) -
      (∑ q ∈ mediumPrimes X z y,
        (↑((twinSurvivors X z).filter (fun m => q ∣ m)).card : ℝ)) / 2 -
      (twinSwitchedTriples X z y).card / 2 - 2*X/z - y - 1 ≤
    ((twinCountedNat X).card : ℝ) := by
  classical
  have hmem (m : ℕ) (hm : m ∈ twinSurvivors X z) :
      (0 < m ∧ m < X) ∧ (m - 2).Prime ∧ m.Coprime 2 ∧
        ∀ p ∈ m.primeFactors, z ≤ (p : ℝ) := (mem_twinSurvivors X m z).mp hm
  have h := twin_chen_sieve_count X z y hz hy hcube (twinSurvivors X z)
    (fun m hm => (hmem m hm).1) (fun m hm => (hmem m hm).2.1)
    (fun m hm => (hmem m hm).2.2.1) (fun m hm => (hmem m hm).2.2.2)
  have hfactors (m : ℕ) (hm : m ∈ twinSurvivors X z) :
      m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y) =
      (mediumPrimes X z y).filter (fun q => q ∣ m) := by
    ext q
    simp only [mediumPrimes, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hqm, hqy⟩
      obtain ⟨hq, hqd, _⟩ := Nat.mem_primeFactors.mp hqm
      have hqN := (Nat.le_of_dvd (hmem m hm).1.1 hqd).trans_lt (hmem m hm).1.2
      exact ⟨⟨hqN,hq,(hmem m hm).2.2.2 q hqm,hqy⟩,hqd⟩
    · rintro ⟨⟨_,hq,_,hqy⟩,hqd⟩
      exact ⟨Nat.mem_primeFactors.mpr ⟨hq,hqd,(hmem m hm).1.1.ne'⟩,hqy⟩
  have htot : (∑ m ∈ twinSurvivors X z,
      (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card) =
      ∑ q ∈ mediumPrimes X z y, ((twinSurvivors X z).filter (fun m => q ∣ m)).card := by
    calc
      _ = ∑ m ∈ twinSurvivors X z,
          ((mediumPrimes X z y).filter (fun q => q ∣ m)).card :=
        Finset.sum_congr rfl (fun m hm => congrArg Finset.card (hfactors m hm))
      _ = _ := divisor_double_count _ _
  have htot' := congrArg (fun n : ℕ => (n : ℝ)) htot
  push_cast at htot'
  rw [show (∑ m ∈ twinSurvivors X z, (↑(m.primeFactors.filter
      (fun p : ℕ => (p : ℝ) < y)).card : ℝ)) = _ from htot'] at h
  apply h.trans
  exact_mod_cast (show ((twinSurvivors X z).filter fun m : ℕ =>
      2 ≤ m ∧ Squarefree m ∧ m.primeFactors.card ≤ 2).card ≤
      (twinCountedNat X).card by
    apply Finset.card_le_card_of_injOn (fun m => m - 2)
    · intro m hm
      obtain ⟨hms,_,hsq,hcard⟩ := Finset.mem_filter.mp hm
      obtain ⟨⟨_,hmN⟩,hpp,hcop,_⟩ := hmem m hms
      have hlength : m.primeFactors.card = m.primeFactorsList.length :=
        List.toFinset_card_of_nodup hsq.nodup_primeFactorsList
      have h2 := hpp.two_le
      have hne : m - 2 ≠ 2 := by
        intro he
        have hm4 : m = 4 := by omega
        subst hm4
        norm_num at hcop
      have hm2 : m - 2 + 2 = m := by omega
      change m - 2 ∈ twinCountedNat X
      unfold twinCountedNat
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega), hpp, by omega, by omega, ?_⟩
      rw [hm2]
      exact ⟨hsq, hlength ▸ hcard⟩
    · intro m hm n hn heq
      change m - 2 = n - 2 at heq
      have := (hmem m (Finset.mem_filter.mp hm).1).2.1.two_le
      have := (hmem n (Finset.mem_filter.mp hn).1).2.1.two_le
      omega)

end TwinSections
