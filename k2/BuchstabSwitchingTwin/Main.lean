import BuchstabSwitchingTwin.Sieve
import BuchstabSwitchingTwin.LeanEval
import BuchstabSwitchingTwin.Remainder
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Top-Level Conditional Twin-Prime Chen Theorem

Assembles the zero-`sorry` twin switching engine (`BuchstabSwitchingTwin.Sieve`) with a single
external analytic premise, `TwinRayEnclosurePremise X₀ c`, the twin analogue of
`BuchstabSwitchingK2.External.AsymptoticRayEnclosurePremiseK2`: under
`DirichletLNonvanishingRightOfHalf`, for every `x ≥ X₀` there are admissible cutoffs
`2 ≤ z ≤ y`, `x + 2 ≤ y ^ 3` with `c · x / (log₂ x + 1)² < switchingBalanceTwin x z y`.

Conclusions:
1. `twin_chen_explicit_of_premise`: for every `x ≥ X₀` there is an odd prime
   `p ∈ [⌊c x / (log₂ x + 1)²⌋, x)` with `Ω(p + 2) ≤ 2`;
2. `twin_chen_infinite_of_premise`: the lean-eval statement
   `{p | p.Prime ∧ HasAtMostTwoPrimeFactors (p + 2)}.Infinite`.
-/

namespace BuchstabSwitchingTwin

open Filter Topology BuchstabSwitchingK2

/-- Lower-envelope function `c · x / (⌊log₂ x⌋ + 1)²`. -/
noncomputable def twinEnvelope (c : ℝ) (x : ℕ) : ℝ :=
  c * (x : ℝ) / ((Nat.log 2 x : ℝ) + 1) ^ 2

/-- The single external analytic premise (twin analogue of the k2 ray enclosure). -/
def TwinRayEnclosurePremise (X₀ : ℕ) (c : ℝ) : Prop :=
  BuchstabSwitching.External.DirichletLNonvanishingRightOfHalf →
    ∀ x : ℕ, X₀ ≤ x →
      ∃ z y : ℕ, 2 ≤ z ∧ z ≤ y ∧ x + 2 ≤ y ^ 3 ∧
        twinEnvelope c x < ((switchingBalanceTwin x z y : ℚ) : ℝ)

/-- Explicit form: every `x ≥ X₀` admits an odd prime `p` with
`⌊c x/(log₂ x + 1)²⌋ ≤ p < x` and `Ω(p + 2) ≤ 2`. -/
theorem twin_chen_explicit_of_premise {X₀ : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hGRH : BuchstabSwitching.External.DirichletLNonvanishingRightOfHalf)
    (hPrem : TwinRayEnclosurePremise X₀ c) (x : ℕ) (hx : X₀ ≤ x) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 2 ∧ ⌊twinEnvelope c x⌋₊ ≤ p ∧ p < x ∧ omegaMult (p + 2) ≤ 2 := by
  obtain ⟨z, y, hz2, hzy, hy3, hlt⟩ := hPrem hGRH x hx
  have hn : ((⌊twinEnvelope c x⌋₊ : ℕ) : ℚ) < switchingBalanceTwin x z y := by
    have h1 : ((⌊twinEnvelope c x⌋₊ : ℕ) : ℝ) < ((switchingBalanceTwin x z y : ℚ) : ℝ) := by
      have hnn : 0 ≤ twinEnvelope c x := by unfold twinEnvelope; positivity
      exact lt_of_le_of_lt (Nat.floor_le hnn) hlt
    exact_mod_cast h1
  exact exists_prime_ge_omegaMult_add_two_le_two_of_switching_gt x z y _ hz2 hzy hy3 hn

/-- `twinEnvelope c (4 ^ k) → ∞` for `c > 0`. -/
theorem twinEnvelope_unbounded {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∀ᶠ k : ℕ in atTop, M ≤ twinEnvelope c (4 ^ k) := by
  -- `(2k+1)^2 / 4^k → 0`
  have hlim : Tendsto (fun k : ℕ => ((2 * (k : ℝ) + 1) ^ 2) / (4 : ℝ) ^ k) atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 4)
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 4)
    have h2 := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 4)
    have := ((h2.const_mul 4).add (h1.const_mul 4)).add h0
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun k => ?_)
    ring
  have hpos : 0 < c / (|M| + 1) := div_pos hc (by positivity)
  filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with k hk
  have hlog : Nat.log 2 (4 ^ k) = 2 * k := by
    have : (4 : ℕ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
    rw [this, Nat.log_pow (by norm_num)]
  unfold twinEnvelope
  rw [hlog]
  push_cast
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have hd : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ 2 := by positivity
  have hk' : (2 * (k : ℝ) + 1) ^ 2 * (|M| + 1) < c * 4 ^ k := by
    rw [div_lt_div_iff₀ h4 (by positivity)] at hk
    linarith
  rw [le_div_iff₀ (by nlinarith [hd]) ]
  have hcomm : (2 * (k : ℝ) + 1) ^ 2 = ((2 * (k : ℝ)) + 1) ^ 2 := rfl
  nlinarith [abs_nonneg M, le_abs_self M, hd]

/-- The lean-eval `chen_theorem` statement, under GRH and the twin ray premise. -/
theorem twin_chen_infinite_of_premise {X₀ : ℕ} {c : ℝ} (hc : 0 < c)
    (hGRH : BuchstabSwitching.External.DirichletLNonvanishingRightOfHalf)
    (hPrem : TwinRayEnclosurePremise X₀ c) :
    {p : ℕ | p.Prime ∧ HasAtMostTwoPrimeFactors (p + 2)}.Infinite := by
  apply chen_infinite_of_forall_exists_ge
  intro n
  obtain ⟨k, hk₁, hkX⟩ :=
    ((twinEnvelope_unbounded hc ((n : ℝ) + 1)).and (eventually_ge_atTop X₀)).exists
  have hX : X₀ ≤ 4 ^ k := hkX.trans (Nat.lt_pow_self (by norm_num)).le
  obtain ⟨p, hp, -, hfl, -, hω⟩ := twin_chen_explicit_of_premise hc.le hGRH hPrem (4 ^ k) hX
  refine ⟨p, ?_, hp, hω⟩
  have : (n : ℝ) + 1 ≤ twinEnvelope c (4 ^ k) := hk₁
  have hfloor : n ≤ ⌊twinEnvelope c (4 ^ k)⌋₊ := by
    apply Nat.le_floor
    linarith
  omega

end BuchstabSwitchingTwin
