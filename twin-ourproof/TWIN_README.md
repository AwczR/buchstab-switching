# Twin-prime half of Chen's theorem under GRH (Lean)

This directory is a copy of Our-Proof's `section-2-3-lean` (https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture, HEAD d5de7d8, Lean 4.35.0, Mathlib 56a0058) together with a new library `TwinSections/` that adapts their Section 3 (log N ≥ 4600 tail, Chen's 1+2) to the twin shift p+2. ChenSections/ is unchanged and is reused with the shift role N := 2 and the length role N := X. Reused with the consent of the Our-Proof authors (Zihao Shen, Nero Ziyu Li et al.), who retain all rights to their code.

Main results (only axioms: propext, Classical.choice, Quot.sound; GRH enters as the hypothesis `ChenSections.GeneralizedRiemannHypothesis`):

- `TwinSections.twin_section_three_under_grh`: for all real x with log x ≥ 4600,
  0.0059·𝔖(2)·x/log²x < #{odd primes p ≤ x : p+2 squarefree, Ω(p+2) ≤ 2}.
- `TwinSections.twin_chen_exists_under_grh`: for x ≥ e^4600 there is such p ≤ x.
- `TwinSections.chen_theorem_under_grh`: {p | p.Prime ∧ HasAtMostTwoPrimeFactors (p+2)}.Infinite (the lean-eval `chen_theorem` statement).

Build: run the three dependency scripts as in Our-Proof's README (see /mnt/project-files/ourproof-repro/lean/SETUP.md for the codeload workaround), `lake exe cache get`, then `lake build TwinSections`.

## Full-range assembly (explicit premises)

`TwinSections.FullRange.twin_full_range_of_premises`: under GRH, if `c ≤ 0.0059·𝔖(2)`, then
`∀ x ≥ 3, c·x/log²x < T(x)` follows from three explicit `Prop` hypotheses (no `axiom` keyword;
`#print axioms` still shows only propext, Classical.choice, Quot.sound):
- `External.GmPsiApStatement`: the Grenié–Molteni ψ(x;d,a) bound, copied verbatim from the type of
  `Conjectures.Goldbach.GmUnsmoothPsiAp` in mygo-math (CGandGameEngineLearner/goldbach-proofs @ 3580c40,
  Lean 4.36), where it is proved; not re-proved here (Lean 4.35);
- `TwinMiddleRangeOfGm c L₁` (L₁ ≤ log x < 4600, from sieve-cell certificates);
- `TwinSmallRangePremise c L₁` (3 ≤ x, log x < L₁, finite computation / published twin-prime counts).
