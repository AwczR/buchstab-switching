import TwinSections.SupportDefs
import ChenSections.UpperBranchAssembly

/-!
# Ordinary twin branch: definitions

Twin-prime analogues of the ordinary-branch objects of
`ChenSections.UpperErrorProof`, `ChenSections.UpperBranchProof`,
`ChenSections.UpperBranchWeights` and `ChenSections.UpperBranchAssembly`.

Adapted from Our-Proof, *The global 1+2 Goldbach conjecture*, Shen–Li et al.,
`section-2-3-lean` (used with the authors' consent).

The ordinary sequence is `p + 2` for the odd primes `p` with `p + 2 < X`
(natural length `X`).  The divisibility test `d ∣ N - p` of the Goldbach file
becomes `d ∣ p + 2`, i.e. the residue `-2 (mod d)`.  The shift data are those of
`N = 2`: sieve primes are the odd primes, and the Rosser rows are `canRow 2 …`.
-/

namespace TwinSections

open Finset Real ChenSections ChenSections.UpperBranchProof ChenSections.UpperBranchWeights
open ChenSections.UpperSupport ChenSections.UpperProduct ChenSections.UpperMassProof
open ChenSections.UpperBranchOrdinary
open scoped Classical

/-- Odd primes `p` with `p + 2 < X`. -/
def twinOrdinaryPrimes (X : ℕ) : Finset ℕ :=
  (Finset.range (X - 2)).filter (fun p => p.Prime ∧ p.Coprime 2)

/-- The ordinary subsequence of modulus `d`: `d ∣ p + 2`. -/
def twinProgressionPrimes (X d : ℕ) : Finset ℕ :=
  (twinOrdinaryPrimes X).filter (fun p => d ∣ p + 2)

/-- All primes `p` with `p + 2 < X`. -/
def twinFullPrimes (X : ℕ) : Finset ℕ := (Finset.range (X - 2)).filter Nat.Prime

/-- The sieving primes (odd primes below `z`, and below the length `X`). -/
noncomputable def twinSievePrimes (X : ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range X).filter fun p => p.Prime ∧ (p : ℝ) < z ∧ ¬ p ∣ 2

/-- Primes of the progression `d ∣ p + 2` whose shift `p + 2` survives the sieve. -/
noncomputable def twinSiftedProgression (X d : ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact (twinProgressionPrimes X d).filter (fun p => survives (twinSievePrimes X z) (p + 2))

/-- Outer primes of the first subtraction (the odd medium primes). -/
noncomputable def twinOuterPrimes (X : ℕ) (z y : ℝ) : Finset ℕ := by
  classical
  exact (mediumPrimes X z y).filter (fun q => ¬ q ∣ 2)

/-- The finite divisor rows needed for the ordinary twin branch. -/
structure TwinOrdinaryRows (X H : ℕ) (L : ℝ) (R : DivisorRow) (T : ℕ → DivisorRow) : Prop where
  bounded : R.bounded
  outer_bounded : ∀ q ∈ twinOuterPrimes X (exp (0.089*L)) (exp ((1/3)*L)), (T q).bounded
  support : ∀ d ∈ R.divisors, d ∈ Finset.Icc 1 H ∧ d.Coprime 2
  outer_support : ∀ q ∈ twinOuterPrimes X (exp (0.089*L)) (exp ((1/3)*L)), ∀ d ∈ (T q).divisors,
    q*d ∈ Finset.Icc 1 H ∧ (q*d).Coprime 2 ∧ q.Coprime d ∧
      ∀ p, p.Prime → p ∣ d → (p:ℝ) < exp (0.089*L)
  lower : ∀ p ∈ twinOrdinaryPrimes X, R.value (p + 2) ≤
      if survives (twinSievePrimes X (exp (0.089*L))) (p + 2) then (1:ℝ) else 0
  upper : ∀ q ∈ twinOuterPrimes X (exp (0.089*L)) (exp ((1/3)*L)), ∀ p ∈ twinProgressionPrimes X q,
    (if survives (twinSievePrimes X (exp (0.089*L))) (p + 2) then (1:ℝ) else 0) ≤ (T q).value (p + 2)
  lower_mass : sieveProduct 2 (exp (0.089*L))*lowerFunction (0.4786/0.089) ≤ R.mass
  upper_mass : ∀ q ∈ twinOuterPrimes X (exp (0.089*L)) (exp ((1/3)*L)),
    (T q).mass ≤ sieveProduct 2 (exp (0.089*L))*ordinaryWeight (log q/L)

end TwinSections
