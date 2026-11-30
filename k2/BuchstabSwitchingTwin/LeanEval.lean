import BuchstabSwitchingTwin.Sieve.Lemma21Hook
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Bridge to the lean-eval `chen_theorem` Statement

Defines `HasAtMostTwoPrimeFactors n` (`n` prime or a product of two primes), shows that
`omegaMult n ≤ 2` with `1 < n` implies it (and that `omegaMult = Ω`), and reduces the infinitude
statement `{p | p.Prime ∧ HasAtMostTwoPrimeFactors (p + 2)}.Infinite` to unbounded twin switching
balances.
-/

namespace BuchstabSwitchingTwin

open BuchstabSwitchingK2

/-- `n` is a prime or a product of two primes. -/
def HasAtMostTwoPrimeFactors (n : ℕ) : Prop :=
  n.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a * b

/-- `omegaMult` agrees with Mathlib's `Ω` (`ArithmeticFunction.cardFactors`). -/
theorem omegaMult_eq_cardFactors (n : ℕ) :
    omegaMult n = ArithmeticFunction.cardFactors n :=
  ArithmeticFunction.cardFactors_apply.symm

theorem hasAtMostTwoPrimeFactors_of_omegaMult_le_two {n : ℕ} (h : omegaMult n ≤ 2)
    (hn : 1 < n) : HasAtMostTwoPrimeFactors n := by
  have hn0 : n ≠ 0 := by omega
  have hlen : n.primeFactorsList.length ≤ 2 := h
  match hlist : n.primeFactorsList with
  | [] =>
    exfalso
    have hprod := Nat.prod_primeFactorsList hn0
    rw [hlist] at hprod
    simp at hprod
    omega
  | [a] =>
    have ha : a.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
    have hprod := Nat.prod_primeFactorsList hn0
    rw [hlist] at hprod
    simp at hprod
    left
    rw [← hprod]
    exact ha
  | [a, b] =>
    have ha : a.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
    have hb : b.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
    have hprod := Nat.prod_primeFactorsList hn0
    rw [hlist] at hprod
    simp at hprod
    exact Or.inr ⟨a, b, ha, hb, hprod.symm⟩
  | _ :: _ :: _ :: _ =>
    exfalso
    rw [hlist] at hlen
    simp only [List.length_cons] at hlen
    omega

/-- Mathlib-`Ω` version. -/
theorem hasAtMostTwoPrimeFactors_of_cardFactors_le_two {n : ℕ}
    (h : ArithmeticFunction.cardFactors n ≤ 2) (hn : 1 < n) : HasAtMostTwoPrimeFactors n :=
  hasAtMostTwoPrimeFactors_of_omegaMult_le_two (by rwa [omegaMult_eq_cardFactors]) hn

/-- If good primes (`omegaMult (p + 2) ≤ 2`) exist beyond every bound, Chen's twin set is
infinite. -/
theorem chen_infinite_of_forall_exists_ge
    (h : ∀ x₀ : ℕ, ∃ p : ℕ, x₀ ≤ p ∧ p.Prime ∧ omegaMult (p + 2) ≤ 2) :
    {p : ℕ | p.Prime ∧ HasAtMostTwoPrimeFactors (p + 2)}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨p, hBp, hp, hω⟩ := h (B + 1)
  have hmem : p ∈ {p : ℕ | p.Prime ∧ HasAtMostTwoPrimeFactors (p + 2)} :=
    ⟨hp, hasAtMostTwoPrimeFactors_of_omegaMult_le_two hω (by omega)⟩
  have := hB hmem
  omega

/-- Lean-eval `chen_theorem` from unbounded twin switching balances. -/
theorem chen_infinite_of_switching_unbounded
    (h : ∀ n : ℕ, ∃ x z y : ℕ, 2 ≤ z ∧ z ≤ y ∧ x + 2 ≤ y ^ 3 ∧
      (n : ℚ) < switchingBalanceTwin x z y) :
    {p : ℕ | p.Prime ∧ HasAtMostTwoPrimeFactors (p + 2)}.Infinite := by
  apply chen_infinite_of_forall_exists_ge
  intro x₀
  obtain ⟨x, z, y, hz2, hzy, hy3, hgt⟩ := h x₀
  obtain ⟨p, hp, -, hx₀p, -, hω⟩ :=
    exists_prime_ge_omegaMult_add_two_le_two_of_switching_gt x z y x₀ hz2 hzy hy3 hgt
  exact ⟨p, hx₀p, hp, hω⟩

/-- Lean-eval `chen_theorem` from unbounded `S₄`-augmented twin switching balances. -/
theorem chen_infinite_of_switchingWithS4_unbounded
    (h : ∀ n : ℕ, ∃ x z y w : ℕ, 2 ≤ z ∧ z ≤ y ∧ w ≤ y ∧ x + 2 ≤ y ^ 3 ∧
      (n : ℚ) < switchingBalanceTwinWithS4 x z y w) :
    {p : ℕ | p.Prime ∧ HasAtMostTwoPrimeFactors (p + 2)}.Infinite := by
  apply chen_infinite_of_forall_exists_ge
  intro x₀
  obtain ⟨x, z, y, w, hz2, hzy, hwy, hy3, hgt⟩ := h x₀
  obtain ⟨p, hp, -, hx₀p, -, hω⟩ :=
    exists_prime_ge_omegaMult_add_two_le_two_of_switchingWithS4_gt x z y w x₀ hz2 hzy hwy hy3 hgt
  exact ⟨p, hx₀p, hp, hω⟩

end BuchstabSwitchingTwin
