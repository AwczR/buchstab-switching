import ChenSections.UpperErrorMertens

/-!
# The twin sieve product

The `N = 2` case of `ChenSections.UpperProduct.ordinary_product_bounds_of_absolute`
and `ChenSections.UpperErrorMertens.ordinary_product_from_integratedPsi`.
For `N = 2` there are no odd prime divisors, so the large-divisor correction is
exactly `1` and no lower bound on `log N` is needed.

Adapted from Our-Proof, *The global 1+2 Goldbach conjecture*, Shen–Li et al.,
`section-2-3-lean` (used with the authors' consent).
-/

namespace TwinSections
open Real ChenSections ChenSections.UpperProduct ChenSections.UpperSupportProof

theorem largeDivisorProduct_two (x : ℝ) : largeDivisorProduct 2 x = 1 := by
  unfold largeDivisorProduct
  rw [Nat.Prime.primeFactors Nat.prime_two, Finset.filter_singleton]
  norm_num

/-- Twin sieve product bounds from an absolute Mertens estimate. -/
theorem twin_product_bounds_of_absolute (x : ℝ) (hx : 0 < x) (ht : 400 ≤ Real.log x)
    (hMertens : |Real.exp Real.eulerMascheroniConstant * Real.log x *
        (∏ p ∈ primesBelow x, mertensFactor p) - 1| ≤ 1/10^11) :
    (1-1/10^10) * Manuscript.singularSeries 2 / Real.log x ≤ sieveProduct 2 x ∧
      sieveProduct 2 x ≤ (1+1/10^10) * Manuscript.singularSeries 2 / Real.log x := by
  have htpos : 0 < Real.log x := by linarith
  have hs := sqrt_above_log x hx ht
  have hsq := Real.sq_sqrt hx.le
  have hbig : 10^14 * Real.log x ≤ x := by
    have h := mul_le_mul hs (show 1000 ≤ Real.sqrt x by linarith) (by norm_num)
      (Real.sqrt_nonneg x)
    nlinarith
  have hxr : 2 < x := by linarith
  let M := Real.exp Real.eulerMascheroniConstant * Real.log x * ∏ p ∈ primesBelow x, mertensFactor p
  have hmo : |M-1| ≤ 1/10^11 := hMertens
  have hcr := twinProduct_ratio x hxr
  have hcu : finiteTwinProduct x / infiniteTwinProduct ≤ 1+1/10^11 := by
    refine hcr.2.trans (add_le_add le_rfl ?_)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨hml,hmu⟩ := abs_le.mp hmo
  have hMpos : 0 ≤ M := by linarith
  have hCpos : 0 ≤ finiteTwinProduct x / infiniteTwinProduct := by linarith [hcr.1]
  have hl : (1-1/10^11) * 1 ≤ M * (finiteTwinProduct x / infiniteTwinProduct) :=
    mul_le_mul (by linarith) hcr.1 (by norm_num) hMpos
  have hu : M * (finiteTwinProduct x / infiniteTwinProduct) ≤ (1+1/10^11)*(1+1/10^11) :=
    mul_le_mul (by linarith) hcu hCpos (by norm_num)
  have heq := ordinary_product_factorization 2 x two_ne_zero even_two hxr
  rw [largeDivisorProduct_two, mul_one] at heq
  change _ = M * (finiteTwinProduct x / infiniteTwinProduct) at heq
  rw [← heq] at hl hu
  have hU := Manuscript.singularSeries_pos 2
  constructor
  · exact (div_le_iff₀ htpos).2 ((le_div_iff₀ hU).1 (le_trans (by norm_num) hl))
  · exact (le_div_iff₀ htpos).2 ((div_le_iff₀ hU).1 (le_trans hu (by norm_num)))

/-- The twin sieve product `∏_{2<p<x} (1-1/(p-1))` is `(1 ± 10⁻¹⁰)·𝔖(2)/log x`
for `log x ≥ 400`, under the integrated ψ bound (RH). -/
theorem twin_product_from_integratedPsi (hpsi : IntegratedPsiBound) (x : ℝ)
    (hx : 0 < x) (ht : 400 ≤ log x) :
    (1-1/10^10)*Manuscript.singularSeries 2/log x ≤ sieveProduct 2 x ∧
      sieveProduct 2 x ≤ (1+1/10^10)*Manuscript.singularSeries 2/log x :=
  twin_product_bounds_of_absolute x hx ht
    (UpperErrorMertens.strict_product_from_integratedPsi hpsi hx ht)

end TwinSections
