import ChenSections.UpperSupport

/-!
# Twin sieve sets (definitions only)

Twin-prime analogues of the sifted sets of `ChenSections.UpperSupport`.

Adapted from Our-Proof, *The global 1+2 Goldbach conjecture*, Shen–Li et al.,
`section-2-3-lean` (used with the authors' consent).

The Goldbach file uses a single `N` both as the shift (`N - p`) and as the
length (`range N`).  For twin primes the shift is `2` (the sequence is `p + 2`)
and the length is a natural number `X` (in applications `X = ⌊x⌋₊ + 3`).
The medium primes are length-only, so `ChenSections.UpperSupport.mediumPrimes X z y`
is reused unchanged.
-/

namespace TwinSections

open scoped BigOperators

/-- Sifted twin sequence: `m = p + 2` with `p` an odd prime and `m < X`, every
prime factor of `m` at least `z`.  (Shift data as for `N = 2`: `m` is coprime
to `2`; length `X`.) -/
noncomputable def twinSurvivors (X : ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Ioo 0 X).filter fun m => (m - 2).Prime ∧ m.Coprime 2 ∧
    ∀ p ∈ m.primeFactors, z ≤ (p : ℝ)

/-- Switched twin triples `(q, r, s)`, counted with multiplicity: primes with
`z ≤ q < y ≤ r ≤ s`, `qrs < X`, `qrs` odd, and every prime factor of `qrs - 2`
not dividing `2` is at least `y`. -/
noncomputable def twinSwitchedTriples (X : ℕ) (z y : ℝ) :
    Finset (ℕ × ℕ × ℕ) := by
  classical
  exact ((Finset.range X) ×ˢ ((Finset.range X) ×ˢ (Finset.range X))).filter fun t =>
    t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ z ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < y ∧
    y ≤ (t.2.1 : ℝ) ∧ t.2.1 ≤ t.2.2 ∧ t.1*t.2.1*t.2.2 < X ∧
    (t.1*t.2.1*t.2.2).Coprime 2 ∧
    ∀ p ∈ (t.1*t.2.1*t.2.2 - 2).primeFactors, p ∣ 2 ∨ y ≤ (p : ℝ)

/-- Twin primes counted at natural length `X`: odd primes `p` with `p + 2 < X`,
`p + 2` squarefree with at most two prime factors. -/
noncomputable def twinCountedNat (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range X).filter fun p => p.Prime ∧ 2 < p ∧ p + 2 < X ∧
    Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2

end TwinSections
