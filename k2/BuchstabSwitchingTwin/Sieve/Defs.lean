import BuchstabSwitchingTwin.Core
import Mathlib.Algebra.Order.Field.Basic

/-!
# Chen Switching Definitions for `Ω(p + 2) ≤ 2`

Twin analogue of `BuchstabSwitchingK2.Sieve.ChenSwitching.Defs`: the sieved set of odd primes
`p < x` whose shift `p + 2` has no odd prime divisor `< z`, divisor/square-divisor counts in
`[z, y)`, the target set `goodTwin x` (`omegaMult (p + 2) ≤ 2`), and the rational switching balance
`switchingBalanceTwin` with the `B`-set and small-prime defect terms.
-/

namespace BuchstabSwitchingTwin

open BuchstabSwitchingK2

/-- Odd primes `p < x` whose shift `p + 2` has no odd prime divisor `< z`. -/
def sievedTwin (x z : ℕ) : Finset ℕ :=
  (twinBasePrimes x).filter (fun p => ∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ 2 → ¬ r ∣ p + 2)

/-- Subset of `sievedTwin x z` with a prescribed divisor `q ∣ p + 2`. -/
def divisibleSievedTwin (x z q : ℕ) : Finset ℕ :=
  (sievedTwin x z).filter (fun p => q ∣ p + 2)

/-- Odd primes `p < x` with `q ^ 2 ∣ p + 2`. -/
def squareDivisibleTwinBase (x q : ℕ) : Finset ℕ :=
  (twinBasePrimes x).filter (fun p => q ^ 2 ∣ p + 2)

/-- Target: odd primes `p < x` with `omegaMult (p + 2) ≤ 2`. -/
def goodTwin (x : ℕ) : Finset ℕ :=
  (Finset.range x).filter (fun p => p.Prime ∧ ¬ p ∣ 2 ∧ omegaMult (p + 2) ≤ 2)

/-- Exact rational switching balance for the twin Chen inequality `p + 2 = P₂`. -/
def switchingBalanceTwin (x z y : ℕ) : ℚ :=
  ((sievedTwin x z).card : ℚ) -
    (1 / 2 : ℚ) * ∑ q ∈ midPrimes z y,
      (((divisibleSievedTwin x z q).card : ℚ) + ((squareDivisibleTwinBase x q).card : ℚ)) -
    (1 / 2 : ℚ) * (((sievedBSet x z y).card : ℚ) + ((smallPrimes y).card : ℚ))

end BuchstabSwitchingTwin
