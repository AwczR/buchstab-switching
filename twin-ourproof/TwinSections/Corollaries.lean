import TwinSections.Statement
import ChenSections.UpperErrors

/-!
# Corollaries of the twin Section 3 statement

From `TwinUpperProposition 4600`: explicit existence of a Chen twin prime below
every `x ≥ exp 4600`, and infinitude of primes `p` with `p + 2` prime or a
product of two primes (the lean-eval `chen_theorem` form).

Adapted from Our-Proof, *The global 1+2 Goldbach conjecture*, Shen–Li et al.,
`section-2-3-lean` (used with the authors' consent).
-/

namespace TwinSections

open ChenSections

theorem card_pos_of_twinUpper (h : TwinUpperProposition 4600) (x : ℝ) (hx : 0 < x)
    (hL : 4600 ≤ Real.log x) : 0 < (twinCounted x).card := by
  have hc := h x hL
  have hn : 0 ≤ 0.0059 * Manuscript.singularSeries 2 * x / (Real.log x)^2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Manuscript.singularSeries_pos 2).le)
      hx.le) (sq_nonneg _)
  exact_mod_cast lt_of_le_of_lt hn hc

/-- Explicit existence: for every `x > 0` with `log x ≥ 4600` there is an odd prime
`p ≤ x` with `p + 2` squarefree and either prime or a product of two distinct primes. -/
theorem exists_of_twinUpper (h : TwinUpperProposition 4600) (x : ℝ) (hx : 0 < x)
    (hL : 4600 ≤ Real.log x) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ x ∧ Squarefree (p + 2) ∧
      ((p + 2).Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ p + 2 = q * r) := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (card_pos_of_twinUpper h x hx hL)
  obtain ⟨_, hpr, h2, hsq, _⟩ := mem_twinCounted.mp hp
  exact ⟨p, hpr, h2, le_of_mem hp hx.le, hsq, prime_or_distinct_semiprime_of_mem hp⟩

theorem exists_of_twinUpper' (h : TwinUpperProposition 4600) (x : ℝ)
    (hx : Real.exp 4600 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ x ∧ Squarefree (p + 2) ∧
      ((p + 2).Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ p + 2 = q * r) := by
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  refine exists_of_twinUpper h x hx0 ?_
  have := Real.log_le_log (Real.exp_pos _) hx
  rwa [Real.log_exp] at this

/-- `exp L / L² ≥ L / 27` for `L ≥ 0`. -/
theorem exp_div_sq_ge (L : ℝ) (hL : 0 < L) : L / 27 ≤ Real.exp L / L^2 := by
  have h1 : (L/3)^3 ≤ Real.exp (L/3) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (L/3)]) 3
  rw [← Real.exp_nat_mul, show ((3:ℕ):ℝ) * (L/3) = L by push_cast; ring] at h1
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- Infinitude of Chen twin primes, in the lean-eval `chen_theorem` form. -/
theorem infinite_of_twinUpper (h : TwinUpperProposition 4600) :
    {p : ℕ | p.Prime ∧ HasAtMostTwoPrimeFactors (p + 2)}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  set L : ℝ := max 4600 (27 * (B + 1) / (0.0059 * 0.74))
  have hL : 4600 ≤ L := le_max_left _ _
  have hLK : 27 * (B + 1) / (0.0059 * 0.74) ≤ L := le_max_right _ _
  set x := Real.exp L
  have hx : 0 < x := Real.exp_pos _
  have hlog : Real.log x = L := Real.log_exp L
  have hc := h x (by rw [hlog]; exact hL)
  rw [hlog] at hc
  have hS := UpperErrors.singularSeries_gt 2
  have hratio := exp_div_sq_ge L (by linarith)
  have hbig : (B : ℝ) + 1 ≤ 0.0059 * Manuscript.singularSeries 2 * x / L^2 := by
    have h1 : (B : ℝ) + 1 ≤ 0.0059 * 0.74 * (L / 27) := by
      rw [div_le_iff₀ (by norm_num)] at hLK; nlinarith
    have h2 : 0.0059 * 0.74 * (L / 27) ≤ 0.0059 * Manuscript.singularSeries 2 * (x / L^2) := by
      apply mul_le_mul (by nlinarith) hratio (by linarith) (by nlinarith)
    calc _ ≤ _ := h1.trans h2
      _ = _ := by ring
  have hsub : twinCounted x ⊆ Finset.range (B + 1) := by
    intro p hp
    have hmem : p ∈ {p : ℕ | p.Prime ∧ HasAtMostTwoPrimeFactors (p + 2)} :=
      ⟨prime_of_mem hp, hasAtMostTwoPrimeFactors_of_mem hp⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hB hmem))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have : ((twinCounted x).card : ℝ) ≤ B + 1 := by exact_mod_cast hcard
  linarith

end TwinSections
