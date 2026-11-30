import TwinSections.UpperBranchComplete
import TwinSections.Corollaries
import ChenSections.IntegratedZetaPerronFormula

/-!
# Twin-prime Chen bound under GRH (Section 3, upper range)

For every real `x` with `log x ≥ 4600`,
`#{odd primes p ≤ x : p + 2 squarefree, Ω(p + 2) ≤ 2} > 0.0059 𝔖(2) x / log² x`,
assuming the generalized Riemann hypothesis (as a hypothesis, not an axiom).

Adapted from Our-Proof, *The global 1+2 Goldbach conjecture*, Shen–Li et al.,
`section-2-3-lean` (used with the authors' consent).
-/

namespace TwinSections

open ChenSections

theorem twin_section_three_under_grh (grh : ChenSections.GeneralizedRiemannHypothesis) :
    ∀ x : ℝ, 4600 ≤ Real.log x →
      0.0059 * Manuscript.singularSeries 2 * x / (Real.log x)^2 < (twinCounted x).card := by
  have : GeneralizedRiemannHypothesis := grh
  exact upper_proposition_of_integrated_psi IntegratedZetaPerron.integrated_psi_bound

/-- Explicit existence below every `x ≥ exp 4600`. -/
theorem twin_chen_exists_under_grh (grh : ChenSections.GeneralizedRiemannHypothesis)
    (x : ℝ) (hx : Real.exp 4600 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ x ∧ Squarefree (p + 2) ∧
      ((p + 2).Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ p + 2 = q * r) :=
  exists_of_twinUpper' (twin_section_three_under_grh grh) x hx

/-- Chen's theorem for twin primes (lean-eval `chen_theorem` form), under GRH. -/
theorem chen_theorem_under_grh (grh : ChenSections.GeneralizedRiemannHypothesis) :
    {p : ℕ | p.Prime ∧ HasAtMostTwoPrimeFactors (p + 2)}.Infinite :=
  infinite_of_twinUpper (twin_section_three_under_grh grh)

end TwinSections
