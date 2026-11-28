import OnePlusOne.Core.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Short-Interval Goldbach Reduction (`OnePlusOne.ShortInterval.FejerReduction`)

Complete Mathlib proofs of the v3 short-interval closures (upgraded from v2's `C₁ = 8`):
1. Unconditional logarithmic bounds from `Real.exp_one_lt_d9`, `Real.log_two_gt_d9`, and
   `Real.one_sub_inv_le_log_of_pos`:
   - `one_lt_log_four`: `1 < Real.log 4`;
   - `three_halves_lt_log_six`: `3 / 2 < Real.log 6`, giving `2 < (Real.log X)^2` for all `X ≥ 6`;
   - `small_range_rat_past_six`: `6 < 4 + (21 / 20) * (Real.log 4)^2`;
   - `small_range_sharp_past_six`: `6 < (81 / 20) + (Real.log (81 / 20))^2`.
2. Unconditional small-range closures on `[4, 4 * 10^18)` / `[81/20, 4 * 10^18)` under
   `EmpiricalGoldbachBase`:
   - `short_interval_small_range` (`C₁ ≥ 2`, `X ∈ [4, 4 * 10^18)`);
   - `short_interval_small_range_rat` (`C₁ ≥ 21 / 20`, `X ∈ [4, 4 * 10^18)`);
   - `short_interval_small_range_sharp` (`C₁ ≥ 1`, `X ∈ [81 / 20, 4 * 10^18)`).
3. `exists_goldbach_of_weighted_pos`: strict positivity of any nonnegative weighted sum of
   `goldbachIndicator` over `[⌈X⌉₊, ⌊X + H⌋₊]` produces an even Goldbach integer in `[X, X + H]`.
4. All-range Theorem 1B v3 closures from a uniform large-range `C₁ = 1` input on `[4 * 10^18, ∞)`:
   - `short_interval_sharp` (`[X, X + (log X)^2]` for ALL `X ≥ 4.05 = 81 / 20`);
   - `short_interval_all_range_rat` (`ShortIntervalProp (21 / 20) 2`, ALL `X ≥ 4`);
   - `short_interval_all_range` (`ShortIntervalProp 2 2`, ALL `X ≥ 4`).
-/

namespace OnePlusOne.ShortInterval

open scoped BigOperators

/-- Unconditional lower bound `1 < Real.log 4`. -/
theorem one_lt_log_four : (1 : ℝ) < Real.log 4 := by
  have he : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he

/-- Unconditional lower bound `3 / 2 < Real.log 6`, proved in one line from `Real.exp_one_lt_d9`:
`exp(3/2)^2 = exp(3) = exp(1)^3 < 2.7182818286^3 < 36 = 6^2`. -/
theorem three_halves_lt_log_six : (3 / 2 : ℝ) < Real.log 6 := by
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have he3_eq : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have he3_lt : Real.exp 3 < 36 := by
    rw [he3_eq]
    have hpow : (Real.exp 1) ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
    have hnum : (2.7182818286 : ℝ) ^ 3 < 36 := by norm_num
    linarith
  have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 = Real.exp 3 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have he32_pos : (0 : ℝ) < Real.exp (3 / 2 : ℝ) := Real.exp_pos (3 / 2)
  have he32_lt : Real.exp (3 / 2 : ℝ) < 6 := by nlinarith
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he32_lt

/-- Unconditional lower bound `1.3862943606 < Real.log 4` from `Real.log_two_gt_d9`. -/
theorem log_four_gt : (1.3862943606 : ℝ) < Real.log 4 := by
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith

/-- Unconditional rational endpoint check: `6 < 4 + (21 / 20) * (Real.log 4)^2`. -/
theorem small_range_rat_past_six : (6 : ℝ) < 4 + (21 / 20 : ℝ) * (Real.log 4) ^ 2 := by
  have h4 : (1.3862943606 : ℝ) < Real.log 4 := log_four_gt
  nlinarith

/-- Unconditional lower bound `1.39864 < Real.log (81 / 20)` via
`log(4.05) = log 4 + log(81/80) ≥ 2 * log 2 + 1/81`. -/
theorem log_405_gt : (1.39864 : ℝ) < Real.log (81 / 20 : ℝ) := by
  have h4 : (1.3862943606 : ℝ) < Real.log 4 := log_four_gt
  have hfrac : (1 - (81 / 80 : ℝ)⁻¹) ≤ Real.log (81 / 80 : ℝ) :=
    Real.one_sub_inv_le_log_of_pos (by norm_num)
  have hsplit : Real.log (81 / 20 : ℝ) = Real.log 4 + Real.log (81 / 80 : ℝ) := by
    rw [show (81 / 20 : ℝ) = 4 * (81 / 80 : ℝ) by norm_num]
    exact Real.log_mul (by norm_num) (by norm_num)
  have hinv : (1 : ℝ) - (81 / 80 : ℝ)⁻¹ = 1 / 81 := by norm_num
  linarith

/-- Unconditional sharp endpoint check: `6 < 4.05 + (Real.log 4.05)^2`. -/
theorem small_range_sharp_past_six : (6 : ℝ) < (81 / 20 : ℝ) + (Real.log (81 / 20 : ℝ)) ^ 2 := by
  have h : (1.39864 : ℝ) < Real.log (81 / 20 : ℝ) := log_405_gt
  nlinarith

/-- Helper: whenever `4 ≤ X < 4 * 10^18` and the interval length `H ≥ 2`, `[X, X + H]` contains an
even Goldbach integer `N ∈ [4, 4 * 10^18]`. -/
private lemma small_range_of_len_ge_two
    (hbase : EmpiricalGoldbachBase) {X H : ℝ}
    (hX4 : 4 ≤ X) (hXlt : X < ((4 * 10 ^ 18 : ℕ) : ℝ)) (hH2 : 2 ≤ H) :
    ∃ N : ℕ, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ X + H ∧ IsGoldbachEven N := by
  let m : ℕ := Nat.ceil X
  have hm_ge : X ≤ (m : ℝ) := Nat.le_ceil X
  have hm_lt : (m : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hm_ge4 : 4 ≤ m := by exact_mod_cast (hX4.trans hm_ge)
  have hm_le_bound : m ≤ 4 * 10 ^ 18 := Nat.ceil_le.mpr hXlt.le
  by_cases hm_ev : Even m
  · exact ⟨m, hm_ge, by linarith, hbase m hm_ge4 hm_le_bound hm_ev⟩
  · let N : ℕ := m + 1
    have hN_ev : Even N := by
      rw [Nat.even_iff] at hm_ev ⊢
      omega
    have hN_ge : X ≤ (N : ℝ) := by push_cast [N]; linarith
    have hN_le : (N : ℝ) ≤ X + H := by push_cast [N]; linarith
    have hN_ge4 : 4 ≤ N := by omega
    have hN_le_bound : N ≤ 4 * 10 ^ 18 := by
      have hEvenTop : Even (4 * 10 ^ 18 : ℕ) := by decide
      have hm_ne : m ≠ 4 * 10 ^ 18 := fun he => hm_ev (he ▸ hEvenTop)
      omega
    exact ⟨N, hN_ge, hN_le, hbase N hN_ge4 hN_le_bound hN_ev⟩

/-- Every `X ∈ [4, 4 * 10^18)` has an even Goldbach integer in `[X, X + C₁ (log X)^2]` whenever `C₁ ≥ 2`. -/
theorem short_interval_small_range
    (hbase : EmpiricalGoldbachBase) {C₁ : ℝ} (hC₁ : 2 ≤ C₁)
    {X : ℝ} (hX4 : 4 ≤ X) (hXlt : X < ((4 * 10 ^ 18 : ℕ) : ℝ)) :
    ∃ N : ℕ, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ X + C₁ * (Real.log X) ^ 2 ∧ IsGoldbachEven N := by
  have hlog : 1 < Real.log X := one_lt_log_four.trans_le (Real.log_le_log (by norm_num) hX4)
  have hlen : 2 ≤ C₁ * (Real.log X) ^ 2 := by
    have hsq : 1 ≤ (Real.log X) ^ 2 := by nlinarith
    nlinarith
  exact small_range_of_len_ge_two hbase hX4 hXlt hlen

/-- Every `X ∈ [4, 4 * 10^18)` has an even Goldbach integer in `[X, X + (21/20) * (log X)^2]`
(splitting at `X = 6`: `N = 6` covers `[4, 6]`, while `(log X)^2 ≥ (log 6)^2 > 9/4 > 2` covers `(6, 4e18)`). -/
theorem short_interval_small_range_rat
    (hbase : EmpiricalGoldbachBase) {C₁ : ℝ} (hC₁ : (21 / 20 : ℝ) ≤ C₁)
    {X : ℝ} (hX4 : 4 ≤ X) (hXlt : X < ((4 * 10 ^ 18 : ℕ) : ℝ)) :
    ∃ N : ℕ, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ X + C₁ * (Real.log X) ^ 2 ∧ IsGoldbachEven N := by
  by_cases hX6 : X ≤ 6
  · have hlog4_pos : 0 < Real.log 4 := lt_trans (by norm_num) one_lt_log_four
    have hlog_le : Real.log 4 ≤ Real.log X := Real.log_le_log (by norm_num) hX4
    have hsq_le : (Real.log 4) ^ 2 ≤ (Real.log X) ^ 2 := by nlinarith
    have h6_le : (6 : ℝ) ≤ X + C₁ * (Real.log X) ^ 2 := by
      have hbase6 := small_range_rat_past_six
      nlinarith
    exact ⟨6, by norm_num; exact hX6, by norm_num; exact h6_le,
      hbase 6 (by norm_num) (by norm_num) (by decide)⟩
  · have h6lt : 6 ≤ X := le_of_not_ge hX6
    have hlog6 : (3 / 2 : ℝ) < Real.log X :=
      three_halves_lt_log_six.trans_le (Real.log_le_log (by norm_num) h6lt)
    have hlen : 2 ≤ C₁ * (Real.log X) ^ 2 := by
      have hsq : 2 ≤ (Real.log X) ^ 2 := by nlinarith
      nlinarith
    exact small_range_of_len_ge_two hbase hX4 hXlt hlen

/-- Sharp small-range closure: every `X ∈ [4.05, 4 * 10^18)` has an even Goldbach integer in
`[X, X + (log X)^2]`. -/
theorem short_interval_small_range_sharp
    (hbase : EmpiricalGoldbachBase)
    {X : ℝ} (hX405 : (81 / 20 : ℝ) ≤ X) (hXlt : X < ((4 * 10 ^ 18 : ℕ) : ℝ)) :
    ∃ N : ℕ, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ X + (Real.log X) ^ 2 ∧ IsGoldbachEven N := by
  by_cases hX6 : X ≤ 6
  · have hlog_pos : 0 < Real.log (81 / 20 : ℝ) := lt_trans (by norm_num) log_405_gt
    have hlog_le : Real.log (81 / 20 : ℝ) ≤ Real.log X := Real.log_le_log (by norm_num) hX405
    have hsq_le : (Real.log (81 / 20 : ℝ)) ^ 2 ≤ (Real.log X) ^ 2 := by nlinarith
    have h6_le : (6 : ℝ) ≤ X + (Real.log X) ^ 2 := by
      have hbase6 := small_range_sharp_past_six
      linarith
    exact ⟨6, by norm_num; exact hX6, by norm_num; exact h6_le,
      hbase 6 (by norm_num) (by norm_num) (by decide)⟩
  · have h6lt : 6 ≤ X := le_of_not_ge hX6
    have hX4 : 4 ≤ X := by linarith
    have hlog6 : (3 / 2 : ℝ) < Real.log X :=
      three_halves_lt_log_six.trans_le (Real.log_le_log (by norm_num) h6lt)
    have hlen : 2 ≤ (Real.log X) ^ 2 := by nlinarith
    exact small_range_of_len_ge_two hbase hX4 hXlt hlen

/-- Existence of an even Goldbach integer in `[X, X + H]` from positivity of any nonnegative
weighted sum over `[⌈X⌉₊, ⌊X + H⌋₊]`. -/
theorem exists_goldbach_of_weighted_pos
    {X H : ℝ} (hX : 4 ≤ X) (_hH : 0 ≤ H)
    (W : ℕ → ℝ) (_hW : ∀ N, 0 ≤ W N)
    (hpos : 0 < ∑ N ∈ Finset.Icc (Nat.ceil X) (Nat.floor (X + H)),
      W N * goldbachIndicator N) :
    ∃ N : ℕ, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ X + H ∧ IsGoldbachEven N := by
  obtain ⟨N, hNmem, hNne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  rw [Finset.mem_Icc] at hNmem
  have hG : IsGoldbachEven N := by
    by_contra hng
    apply hNne
    rw [goldbachIndicator_eq_zero_of_not hng, mul_zero]
  have hNX : X ≤ (N : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast hNmem.1)
  have hNXH : (N : ℝ) ≤ X + H := (by exact_mod_cast hNmem.2 : (N : ℝ) ≤ Nat.floor (X + H)).trans
    (Nat.floor_le (by linarith))
  exact ⟨N, hNX, hNXH, hG⟩

/-- **Sharp Theorem 1B v3** (`[X, X + (log X)^2]`, `∀ X ≥ 4.05 = 81/20`). -/
theorem short_interval_sharp
    (hbase : EmpiricalGoldbachBase)
    (hlarge : ∀ X : ℝ, ((4 * 10 ^ 18 : ℕ) : ℝ) ≤ X →
      ∃ N : ℕ, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ X + (Real.log X) ^ 2 ∧ IsGoldbachEven N) :
    ∀ X : ℝ, (81 / 20 : ℝ) ≤ X →
      ∃ N : ℕ, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ X + (Real.log X) ^ 2 ∧ IsGoldbachEven N := by
  intro X hX405
  by_cases hsmall : X < ((4 * 10 ^ 18 : ℕ) : ℝ)
  · exact short_interval_small_range_sharp hbase hX405 hsmall
  · exact hlarge X (le_of_not_gt hsmall)

/-- **Rational All-Range Theorem 1B v3** (`[X, X + (21/20) * (log X)^2]`, `∀ X ≥ 4`,
within `0.9%` of the theoretical sharp floor `2 / (log 4)^2 = 1.04068...`). -/
theorem short_interval_all_range_rat
    (hbase : EmpiricalGoldbachBase)
    (hlarge : ∀ X : ℝ, ((4 * 10 ^ 18 : ℕ) : ℝ) ≤ X →
      ∃ N : ℕ, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ X + (Real.log X) ^ 2 ∧ IsGoldbachEven N) :
    ShortIntervalProp (21 / 20) 2 := by
  intro X hX4
  by_cases hsmall : X < ((4 * 10 ^ 18 : ℕ) : ℝ)
  · exact short_interval_small_range_rat hbase (le_refl _) hX4 hsmall
  · obtain ⟨N, hNX, hNle, hG⟩ := hlarge X (le_of_not_gt hsmall)
    have hsq : 0 ≤ (Real.log X) ^ 2 := sq_nonneg (Real.log X)
    exact ⟨N, hNX, by linarith, hG⟩

/-- **Integer All-Range Theorem 1B v3** (`[X, X + 2 * (log X)^2]`, `∀ X ≥ 4`; 4× tighter than v2's `8`). -/
theorem short_interval_all_range
    (hbase : EmpiricalGoldbachBase)
    (hlarge : ∀ X : ℝ, ((4 * 10 ^ 18 : ℕ) : ℝ) ≤ X →
      ∃ N : ℕ, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ X + (Real.log X) ^ 2 ∧ IsGoldbachEven N) :
    ShortIntervalProp 2 2 := by
  intro X hX4
  obtain ⟨N, hNX, hNle, hG⟩ := short_interval_all_range_rat hbase hlarge X hX4
  have hsq : 0 ≤ (Real.log X) ^ 2 := sq_nonneg (Real.log X)
  exact ⟨N, hNX, by linarith, hG⟩

end OnePlusOne.ShortInterval
