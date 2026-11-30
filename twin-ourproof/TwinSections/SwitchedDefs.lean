import ChenSections.UpperBranchCanonicalSwitch
import ChenSections.UpperErrorRect
import TwinSections.SupportDefs

/-!
# Twin switched branch: shared definitions

Twin-prime analogues of the rectangle objects of `ChenSections.UpperBranchRect`
and `ChenSections.UpperBranchSwitchAssembly`.

Adapted from Our-Proof, *The global 1+2 Goldbach conjecture*, Shen–Li et al.,
`section-2-3-lean` (used with the authors' consent).

The Goldbach rectangle objects are defined on `rectPairs N` (length role) with
the congruence `q·n ≡ N` (shift role).  For twin primes the rectangles are
`rectPairs X` (natural length `X`, reused unchanged) and the residue is `2`:
a switched triple `(q,r,s)` contributes `qrs - 2`, so the sieve tests
`q·n ≡ 2 (mod d)`.  The switched triples themselves are
`TwinSections.twinSwitchedTriples` from `TwinSections.SupportDefs`.
-/

namespace TwinSections
open Real Finset ChenSections ChenSections.UpperBranchRect ChenSections.UpperBranchWeights
open ChenSections.UpperBranchProof ChenSections.UpperSupportProof ChenSections.UpperMassProof
open scoped Classical

/-- Membership in the twin switched triples, unfolded (instance-robust). -/
theorem mem_twinSwitchedTriples {X : ℕ} {z y : ℝ} {t : ℕ × ℕ × ℕ} :
    t ∈ twinSwitchedTriples X z y ↔
      (t.1 < X ∧ t.2.1 < X ∧ t.2.2 < X) ∧ t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      z ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < y ∧ y ≤ (t.2.1 : ℝ) ∧ t.2.1 ≤ t.2.2 ∧ t.1*t.2.1*t.2.2 < X ∧
      (t.1*t.2.1*t.2.2).Coprime 2 ∧
      ∀ p ∈ (t.1*t.2.1*t.2.2 - 2).primeFactors, p ∣ 2 ∨ y ≤ (p : ℝ) := by
  unfold twinSwitchedTriples
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]

/-- The strict sieve on the shifted products `q·n - 2`. -/
def twinRectKeep (P : Finset ℕ) (v : ℕ × ℕ) : Prop :=
  ∀ p ∈ P, ¬Nat.ModEq p (v.1*v.2) 2

noncomputable def twinRectSifted (X : ℕ) (Z Y y : ℝ) (P : Finset ℕ) :=
  (rectPairs X Z Y y).filter (twinRectKeep P)

/-- Congruence column `q·n ≡ 2 (mod d)` of a rectangle of length `X`. -/
noncomputable def twinRectColumn (X : ℕ) (Z Y y : ℝ) (d : ℕ) :=
  (rectPairs X Z Y y).filter (fun v => Nat.ModEq d (v.1*v.2) 2)

/-- Sum of the column discrepancies of one occupied block. -/
noncomputable def twinBlockError (X : ℕ) (L : ℝ) (D : Finset ℕ) (i : ℕ) : ℝ :=
  ∑ d ∈ D, |((twinRectColumn X (blockStart (exp (0.089*L)) i)
    (blockEnd (exp (0.089*L)) (exp (L/3)) i) (exp (L/3)) d).card:ℝ)-
    ((rectPairs X (blockStart (exp (0.089*L)) i) (blockEnd (exp (0.089*L)) (exp (L/3)) i)
      (exp (L/3))).card:ℝ)/(d.totient:ℝ)|

/-- An upper sieve row for the twin switched rectangles: sifting by the odd
primes below `y = exp (L/3)` (shift data of `N = 2`). -/
structure TwinSwitchedRow (X : ℕ) (L : ℝ) (R : DivisorRow) : Prop where
  bounded : R.bounded
  upper : ∀ i ∈ occupied X (exp (0.089*L)) (exp (L/3)),
    ∀ v ∈ rectPairs X (blockStart (exp (0.089*L)) i) (blockEnd (exp (0.089*L)) (exp (L/3)) i) (exp (L/3)),
      (if twinRectKeep (eligiblePrimes 2 (exp (L/3))) v then (1:ℝ) else 0) ≤
        divisorWeight R.divisors R.coefficient (fun d => Nat.ModEq d (v.1*v.2) 2)
  mass : R.mass ≤ UpperProduct.sieveProduct 2 (exp (L/3))*upperFunction (0.474/(1/3))

end TwinSections
