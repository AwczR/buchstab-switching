import BuchstabSwitchingK2.Core.MultiplicativeOmega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# Twin-Prime Shifted Sets and Bilinear `b`-Sets

Twin analogue of `BuchstabSwitchingK2.Core.ShiftedPrimesK2.Sets`: the role of `N - p` is
played by `p + 2`, and every coprimality condition `¬ r ∣ N` becomes `¬ r ∣ 2` (i.e. `r` odd).

Defines the base set `twinBasePrimes x` (odd primes `p < x`), `midPrimes z y`, `smallPrimes y`,
bilinear prime triples `bTriples x z y` with `p₁ * p₂ * p₃ < x + 2`, their shifted values
`bSet x z y` (`p₁ * p₂ * p₃ - 2`), the sieved subset `sievedBSet x z y`, and the coprimality lemma
`not_dvd_two_of_dvd_add_two`.
-/

namespace BuchstabSwitchingTwin

open BuchstabSwitchingK2

/-- Odd primes `p < x` (primes not dividing `2`). -/
def twinBasePrimes (x : ℕ) : Finset ℕ :=
  (Finset.range x).filter (fun p => p.Prime ∧ ¬ p ∣ 2)

/-- Candidate odd prime divisors in `[z, y)`. -/
def midPrimes (z y : ℕ) : Finset ℕ :=
  (Finset.Ico z y).filter (fun q => q.Prime ∧ ¬ q ∣ 2)

/-- Odd primes `p < y`. -/
def smallPrimes (y : ℕ) : Finset ℕ :=
  (Finset.range y).filter (fun p => p.Prime ∧ ¬ p ∣ 2)

/-- Ordered bilinear odd prime triples `(p₁, p₂, p₃)` with `p₁ ∈ [z, y)`, `p₂, p₃ ∈ [y, x + 2)`,
`p₂ ≤ p₃`, and `p₁ * p₂ * p₃ < x + 2` (so that `p₁ * p₂ * p₃ - 2 < x`). -/
def bTriples (x z y : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Ico z y).product ((Finset.Ico y (x + 2)).product (Finset.Ico y (x + 2)))).filter
    fun ⟨p₁, p₂, p₃⟩ =>
      p₂ ≤ p₃ ∧ p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
      ¬ p₁ ∣ 2 ∧ ¬ p₂ ∣ 2 ∧ ¬ p₃ ∣ 2 ∧ p₁ * p₂ * p₃ < x + 2

/-- Shifted values `p₁ * p₂ * p₃ - 2` arising from `bTriples x z y`. -/
def bSet (x z y : ℕ) : Finset ℕ :=
  (bTriples x z y).image (fun t => t.1 * t.2.1 * t.2.2 - 2)

/-- Elements of `bSet x z y` having no odd prime divisor `r < y`. -/
def sievedBSet (x z y : ℕ) : Finset ℕ :=
  (bSet x z y).filter (fun b => ∀ r ∈ Finset.range y, r.Prime → ¬ r ∣ 2 → ¬ r ∣ b)

/-- If `p` is an odd prime, every prime factor `r ∣ p + 2` is odd. -/
theorem not_dvd_two_of_dvd_add_two {p r : ℕ} (hp_prime : p.Prime) (hp_odd : ¬ p ∣ 2)
    (hr_prime : r.Prime) (hr_add : r ∣ p + 2) :
    ¬ r ∣ 2 := by
  intro hr2
  have hrp : r ∣ p := by
    have h := Nat.dvd_sub hr_add hr2
    simpa using h
  have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr_prime hp_prime).mp hrp
  subst heq
  exact hp_odd hr2

end BuchstabSwitchingTwin
