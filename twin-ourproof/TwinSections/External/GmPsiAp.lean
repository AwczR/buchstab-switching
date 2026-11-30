import Mathlib

/-!
# External input: Grenié–Molteni explicit ψ(x; d, a) bound under GRH

`GmPsiApStatement` is copied verbatim (as a `Prop`, not an `axiom`) from the type of
`Conjectures.Goldbach.GmUnsmoothPsiAp` in mygo-math
(https://github.com/CGandGameEngineLearner/goldbach-proofs, commit
3580c40588f206fd52ee47ddc504790a8bf211ee, file
`lean/Conjectures/Goldbach/GmUnsmoothPsiAp.lean`, Lean v4.36.0 + Mathlib fc4f59e5),
where it is proved with only `propext`, `Classical.choice`, `Quot.sound`.

This project (Lean v4.35.0 + Mathlib 56a0058) does not re-prove it; it enters our theorems
only as an explicit hypothesis, so our axiom audit is unchanged.
GRH appears inline as the first hypothesis, exactly as upstream.
-/

namespace TwinSections.External

/-- Grenié–Molteni, Cor. 1 (as formalized in mygo-math): under GRH, for `x ≥ 100`, `d ≥ 3`,
`(a, d) = 1`, `|ψ(x; d, a) − x/φ(d)| ≤ √x (log² x/(8π) + log d log x/(2π) + ¾ log x + ½ log d)`. -/
def GmPsiApStatement : Prop :=
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ (x : ℝ) (d a : ℕ), 100 ≤ x → 3 ≤ d → Nat.Coprime a d → |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a), ArithmeticFunction.vonMangoldt n) - x / (Nat.totient d : ℝ)| ≤ Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) + (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ))

end TwinSections.External
