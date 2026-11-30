import ChenSections.Manuscript

/-!
# Twin-prime Chen statement

The counted set, the target statement and conversions to the `chen_theorem`
form `HasAtMostTwoPrimeFactors`.

Adapted from Our-Proof, *The global 1+2 Goldbach conjecture*, Shen–Li et al.,
`section-2-3-lean` (used with the authors' consent).
-/

namespace TwinSections

open scoped BigOperators

/-- Odd primes `p ≤ x` with `p + 2` squarefree and with at most two prime
factors counted with multiplicity. -/
noncomputable def twinCounted (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊x⌋₊ + 1)).filter fun p => p.Prime ∧ 2 < p ∧
    Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2

/-- The form used by the lean-eval `chen_theorem` statement. -/
def HasAtMostTwoPrimeFactors (n : ℕ) : Prop :=
  n.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a * b

/-- Twin Section 3 target with threshold `L₀`. -/
def TwinUpperProposition (L₀ : ℝ) : Prop :=
  ∀ x : ℝ, L₀ ≤ Real.log x →
    0.0059 * ChenSections.Manuscript.singularSeries 2 * x / (Real.log x)^2 <
      (twinCounted x).card

theorem mem_twinCounted {x : ℝ} {p : ℕ} :
    p ∈ twinCounted x ↔ p ≤ ⌊x⌋₊ ∧ p.Prime ∧ 2 < p ∧
      Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2 := by
  classical
  simp [twinCounted]

/-- Squarefree with at most two prime factors: prime or a product of two
distinct primes. -/
theorem prime_or_distinct_semiprime_of_mem {x : ℝ} {p : ℕ} (hp : p ∈ twinCounted x) :
    (p + 2).Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ p + 2 = q * r := by
  obtain ⟨_, _, _, hsq, hlen⟩ := mem_twinCounted.mp hp
  exact ChenSections.Manuscript.prime_or_distinct_semiprime (by omega) hsq hlen

theorem hasAtMostTwoPrimeFactors_of_mem {x : ℝ} {p : ℕ} (hp : p ∈ twinCounted x) :
    HasAtMostTwoPrimeFactors (p + 2) := by
  rcases prime_or_distinct_semiprime_of_mem hp with h | ⟨q, r, hq, hr, _, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨q, r, hq, hr, h⟩

theorem prime_of_mem {x : ℝ} {p : ℕ} (hp : p ∈ twinCounted x) : p.Prime :=
  (mem_twinCounted.mp hp).2.1

theorem le_of_mem {x : ℝ} {p : ℕ} (hp : p ∈ twinCounted x) (hx : 0 ≤ x) : (p : ℝ) ≤ x :=
  (Nat.cast_le.mpr (mem_twinCounted.mp hp).1).trans (Nat.floor_le hx)

end TwinSections
