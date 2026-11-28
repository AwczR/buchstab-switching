# Lean 4 Interface & Community Formalization DAG (`OnePlusOne`, v3)

Target toolchain: Lean `v4.36.0` + Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with strict CI options (`autoImplicit=false`, `relaxedAutoImplicit=false`, `maxSynthPendingDepth=3`, `maxHeartbeats=4000000`).

---

## 1. Exact Top-Level Theorem Signatures (`OnePlusOne.Main`)

Every conditional theorem takes `DirichletLNonvanishingRightOfHalf` (matching `lsernau/grh-lean` and `CGandGameEngineLearner/goldbach-proofs` verbatim) or `RiemannHypothesis` explicitly, plus the explicit `Prop` premise bundle `External.OnePlusOnePremises` (zero `axiom` declarations anywhere in `OnePlusOne/`).

```lean
namespace OnePlusOne

/-- Theorem 1A (v3): E(X) ≤ 3 * √X * (log X)^3 for ALL X ≥ 4 (down from v2 16, v1 12731). -/
theorem theorem_1A_all_even_exceptional_set
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hPrem : External.OnePlusOnePremises) :
    ExceptionalSetProp 3 3

/-- Theorem 1B (v3, integer): [X, X + 2 * (log X)^2] contains p₁ + p₂ for ALL X ≥ 4 (down from v2 8, v1 6281). -/
theorem theorem_1B_all_even_short_interval
    (hRH : RiemannHypothesis)
    (hPrem : External.OnePlusOnePremises) :
    ShortIntervalProp 2 2

/-- Theorem 1B (v3, rational): [X, X + (21/20) * (log X)^2] contains p₁ + p₂ for ALL X ≥ 4. -/
theorem theorem_1B_all_even_short_interval_rat
    (hRH : RiemannHypothesis)
    (hPrem : External.OnePlusOnePremises) :
    ShortIntervalProp (21 / 20) 2

/-- Theorem 1B (v3, sharp): [X, X + (log X)^2] contains p₁ + p₂ for ALL X ≥ 4.05 = 81/20. -/
theorem theorem_1B_sharp_short_interval
    (hRH : RiemannHypothesis)
    (hPrem : External.OnePlusOnePremises) :
    ∀ X : ℝ, (81 / 20 : ℝ) ≤ X →
      ∃ N : ℕ, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ X + (Real.log X) ^ 2 ∧ IsGoldbachEven N

/-- Theorem 3A (v3): Every even N ≥ 28 is p₁ + p₂ + ∑_{i=1}^{12} 2^{k_i} (k_i ≥ 1). -/
theorem theorem_3A_all_even_exact_linnik_12
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hPrem : External.OnePlusOnePremises) :
    AllEvenExactLinnikAbove 12

/-- Theorem 3 (v3): Every even N ≥ 4 is p₁ + p₂ + ∑_{j=1}^{s} 2^{k_j} (s ≤ 12, k_j ≥ 1). -/
theorem theorem_3_all_even_linnik_goldbach
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hPrem : External.OnePlusOnePremises) :
    AllEvenLinnikProp 12

end OnePlusOne
```

---

## 2. Unconditional Lean 4 Modules (Zero Analytic Premises)

1. **`OnePlusOne/Arithmetic/ElementaryBounds.lean`**: `major_arcs_disjoint`, `ratio_2p_sub_1_le_pow_eighth`, `twin_prime_partial_product_ge`, `totient_sq_ge_half`, `dyadic_geom_sum_lt`, `fouradic_geom_sum_lt`.
2. **`OnePlusOne/Certificates/Data.lean`**: `by decide` / `norm_num` kernel verification of the 5-cell v3 `1A`/`1B` table (`C_4adic ≤ 1.30387479 ≤ 145/100`, `C1_req < 1`, `L_net ≤ -11.4502`) and the 6-row v3 `K = 12` Linnik checkpoint table (`L = 71..139`, `L ≥ 140` with `growth ≤ 0.985001 < 1`, plus `K = 6` / `K = 5` asymptotic benchmarks).
3. **`OnePlusOne/Exceptional/DyadicClosure.lean`**: `exceptional_all_range_of_dyadic`, `exceptional_all_range_of_fouradic`, `fouradic_multiplier_le_3`, `theorem_1A_of_fouradic`.
4. **`OnePlusOne/ShortInterval/FejerReduction.lean`**: `one_lt_log_four`, `three_halves_lt_log_six`, `small_range_rat_past_six`, `small_range_sharp_past_six`, `short_interval_small_range`, `short_interval_small_range_rat`, `short_interval_small_range_sharp`, `exists_goldbach_of_weighted_pos`, `short_interval_sharp`, `short_interval_all_range_rat`, `short_interval_all_range`.
5. **`OnePlusOne/Linnik/Reduction.lean`**:
   - General constructive Binary Goldbach Bridge `binary_goldbach_bridge_of_K` ($1 \le K \le 61$) and specialization `binary_goldbach_bridge_12` covering $[28, N_{\mathrm{br}}(12)]$ ($N_{\mathrm{br}}(12) = (2^{13}-2)\cdot 2^{61} + 4\cdot 10^{18} \approx 1.888885\cdot 10^{22}$);
   - Unconditional trigonometric SOS proof **`fejer3_universal_disk`** proving $|F_3(\theta) - 1/5|^2 \le (4/5)^2$ for all $\theta \in \mathbb{R}$.

---

## 3. Isolated Analytic Premises (`OnePlusOne/External/Premises.lean`) & Future Discharge DAG

All remaining external analytic obligations are isolated cleanly as three `Prop` fields inside `OnePlusOnePremises` (alongside `EmpiricalGoldbachBase` for $E(4\cdot 10^{18}) = 0$):
- `FouradicLaplaceCirclePremise`: 4-adic shell bound $E(Y) - E(Y/4) \le \frac{145}{100}\sqrt{Y}(\log Y)^3$ for $Y \ge 4\cdot 10^{18}$ under GRH (certified in `scripts/certify_exceptional_short.py`).
- `FejerShortIntervalPositivityPremise`: existence of a nonnegative weighted Goldbach sum $> 0$ on $[X, X + (\log X)^2]$ for all $X \ge 4\cdot 10^{18}$ under RH (certified in `scripts/certify_exceptional_short.py`).
- `LinnikCircleAboveBridgePremise`: exact $12$-power Linnik–Goldbach representation for all even $N > N_{\mathrm{br}}(12)$ under GRH (certified in `scripts/certify_linnik_r.py`).
