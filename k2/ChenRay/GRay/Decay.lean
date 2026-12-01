import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The decay lemma of the ray certificates

Every error term of a ray certificate is written as `E(L1) · g(λ)`, `λ = L / L1 ≥ 1`, with
`0 ≤ g(λ) ≤ exp(-a (λ - 1)) · λ^k`. When `0 ≤ k ≤ a` the majorant is at most `1`
(`decay_le_one`), so the term never exceeds its value at `L1` (`term_le`).

Proof: `λ^k = exp(k log λ) ≤ exp(k (λ - 1)) ≤ exp(a (λ - 1))`.
-/

namespace ChenRay.GRay

open Real

/-- `exp(-a(λ-1)) λ^k ≤ 1` for `0 ≤ k ≤ a` and `λ ≥ 1`. -/
theorem decay_le_one {a k l : ℝ} (hk : 0 ≤ k) (hka : k ≤ a) (hl : 1 ≤ l) :
    exp (-a * (l - 1)) * l ^ k ≤ 1 := by
  have hl0 : 0 < l := by linarith
  rw [rpow_def_of_pos hl0, ← exp_add]
  have hlog : log l ≤ l - 1 := log_le_sub_one_of_pos hl0
  have h1 : log l * k ≤ (l - 1) * k := mul_le_mul_of_nonneg_right hlog hk
  have h2 : (l - 1) * k ≤ (l - 1) * a := mul_le_mul_of_nonneg_left hka (by linarith)
  apply exp_le_one_iff.2
  nlinarith

/-- A certificate term `E · g(λ)` with `0 ≤ E` and `g(λ) ≤ exp(-a(λ-1)) λ^k`, `0 ≤ k ≤ a`,
is at most its value `E` at `λ = 1`. -/
theorem term_le {E a k l g : ℝ} (hE : 0 ≤ E) (hk : 0 ≤ k) (hka : k ≤ a) (hl : 1 ≤ l)
    (hg : g ≤ exp (-a * (l - 1)) * l ^ k) : E * g ≤ E := by
  have := (hg.trans (decay_le_one hk hka hl))
  nlinarith

/-- A finite sum of such terms is at most the sum of the values at `L1`. -/
theorem sum_terms_le {ι : Type*} (s : Finset ι) (E a k g : ι → ℝ) {l : ℝ} (hl : 1 ≤ l)
    (h : ∀ i ∈ s, 0 ≤ E i ∧ 0 ≤ k i ∧ k i ≤ a i ∧ g i ≤ exp (-a i * (l - 1)) * l ^ k i) :
    ∑ i ∈ s, E i * g i ≤ ∑ i ∈ s, E i :=
  Finset.sum_le_sum fun i hi =>
    term_le (h i hi).1 (h i hi).2.1 (h i hi).2.2.1 hl (h i hi).2.2.2

end ChenRay.GRay
