import TwinSections.OrdinaryProof
import TwinSections.OrdinaryAP
import TwinSections.SwitchedProduct
import ChenSections.UpperBranchCanonical

/-!
# Ordinary twin branch: rows, budget and the flexible error form

Twin analogues of `ChenSections.UpperBranchAssembly.ordinary_from_rows_budget`,
`ChenSections.UpperBranchCanonical.ordinary_rows_tight`,
`ChenSections.UpperBranchFlexible.ordinary_with_error` and a wrapper for
`ChenSections.UpperBranchOrdinary.ordinary_prime_sum`.  The Rosser rows are the
shift-only rows `canRow 2 …`; the level `⌊0.305·√X/(L³√L)⌋` comes from the length `X`.
The singular series is `𝔖(2)` and the prime count is `#{odd p : p + 2 < X}`.

Adapted from Our-Proof, *The global 1+2 Goldbach conjecture*, Shen–Li et al.,
`section-2-3-lean` (used with the authors' consent).
-/

namespace TwinSections

open Real Finset ChenSections UpperSupport UpperSupportProof UpperProduct UpperBranchProof
open UpperBranchWeights UpperBranchOrdinary UpperMassProof UpperBranchMass
open scoped Classical

/-- The outer prime sum over the odd medium primes. -/
theorem twin_ordinary_prime_sum (hpsi : IntegratedPsiBound) {L : ℝ} (hL : 4600 ≤ L) (X : ℕ) :
    (∑ q ∈ twinOuterPrimes X (exp (0.089*L)) (exp ((1/3)*L)),
       upperFunction ((0.4786-log q/L)/0.089)/(q.totient:ℝ)) ≤
      ((∫ u in (0.089:ℝ)..(1/3:ℝ), upperFunction ((0.4786-u)/0.089)/u) +
         2*upperFunction ((0.4786-1/3)/0.089)/L^2)/(1-10^(-15:ℤ)) := by
  obtain ⟨P, hPX, hP⟩ := Nat.exists_infinite_primes X
  have hL0 : 0 < L := by linarith
  have hsub : twinOuterPrimes X (exp (0.089*L)) (exp ((1/3)*L)) ⊆
      outerPrimes P (exp (0.089*L)) (exp ((1/3)*L)) := by
    intro q hq
    obtain ⟨hm, _⟩ := mem_filter.mp hq
    obtain ⟨hr, hpr, ha, hb⟩ := mem_filter.mp hm
    have hqX := mem_range.mp hr
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hpr, ha, hb⟩, ?_⟩
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hpr hP).mp hd
    omega
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_) (ordinary_prime_sum hpsi hL P)
  intro q hq _
  obtain ⟨_, hp, ha, hb⟩ := mem_filter.mp (mem_filter.mp hq).1
  have hp0 : 0 < (q:ℝ) := by exact_mod_cast hp.pos
  have hx := log_le_log (exp_pos _) ha
  have hy := log_lt_log hp0 hb
  rw [log_exp] at hx hy
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply upperFunction_nonneg
  constructor
  · apply (le_div_iff₀ (by norm_num)).mpr
    linarith only [(div_lt_iff₀ hL0).mpr hy]
  · unfold UpperSieveIntegrals.sieveParameter
    apply (div_le_iff₀ (by norm_num)).mpr
    linarith only [(le_div_iff₀ hL0).mpr hx]

/-- The ordinary finite twin sieve with the numerical margin of Section 3. -/
theorem twin_ordinary_from_rows_budget (hpsi : IntegratedPsiBound)
    (X H : ℕ) (hX : X ≠ 0) {L : ℝ} (hlog : log X = L) (hL : 4600 ≤ L)
    (B E : ℝ) (hB : 0 ≤ B)
    (hBE : (3/2)*(H:ℝ)*B ≤ E*(Manuscript.singularSeries 2*X/L^2))
    (hA : (X:ℝ)/L ≤ (twinOrdinaryPrimes X).card ∧
      ((twinOrdinaryPrimes X).card:ℝ) ≤ (1+2/L)*X/L)
    (hap : ∀ d ∈ Finset.Icc 1 H, d.Coprime 2 →
      |((twinProgressionPrimes X d).card:ℝ)-((twinOrdinaryPrimes X).card:ℝ)/(d.totient:ℝ)| ≤ B)
    (R : DivisorRow) (T : ℕ → DivisorRow) (hrows : TwinOrdinaryRows X H L R T) :
    (11.2273-9.0704-E)*(Manuscript.singularSeries 2*X/L^2) <
      ((twinSurvivors X (exp (0.089*L))).card:ℝ) -
      (∑ q ∈ mediumPrimes X (exp (0.089*L)) (exp ((1/3)*L)),
        (((twinSurvivors X (exp (0.089*L))).filter (fun m => q∣m)).card:ℝ))/2 := by
  let V := sieveProduct 2 (exp (0.089*L))
  let U := Manuscript.singularSeries 2
  let scale := U*X/L^2
  let A : ℝ := (twinOrdinaryPrimes X).card
  let Q := twinOuterPrimes X (exp (0.089*L)) (exp ((1/3)*L))
  let I := (∫ u in (0.089:ℝ)..(1/3), ordinaryWeight u/u) + 2*ordinaryWeight (1/3)/L^2
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < (X:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX
  have hU : 0.74 < U := UpperErrors.singularSeries_gt 2
  have hs : 0 < scale := div_pos (mul_pos (by linarith : 0<U) hN0) (sq_pos_of_pos hL0)
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  have hv := twin_product_from_integratedPsi hpsi (exp (0.089*L)) (exp_pos _)
    (by rw [log_exp]; linarith)
  rw [log_exp] at hv
  rw [show (1:ℝ)/10^10=10^(-10:ℤ) by norm_num] at hv
  change (1-(10:ℝ)^(-10:ℤ))*U/(0.089*L) ≤ V ∧ V ≤ (1+(10:ℝ)^(-10:ℤ))*U/(0.089*L) at hv
  obtain ⟨hm0,hm1,_⟩ := main_budgets L hL
  change (1+2/L)*(1+10^(-10:ℤ))/(2*0.089*(1-10^(-15:ℤ)))*I < 9.0704 at hm1
  have hv0 : 0 ≤ V := (div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)).trans hv.1
  have hf : 0 ≤ lowerFunction (0.4786/0.089) :=
    nonneg_of_mul_nonneg_right (le_trans (by norm_num : (0:ℝ) ≤ 11.2273) hm0.le) (by norm_num)
  have hlow : 11.2273*scale < A*R.mass := by
    calc
      _ < ((1-10^(-10:ℤ))/0.089*lowerFunction (0.4786/0.089))*scale := mul_lt_mul_of_pos_right hm0 hs
      _ = ((X:ℝ)/L)*(((1-10^(-10:ℤ))*U/(0.089*L))*lowerFunction (0.4786/0.089)) := by unfold scale; ring
      _ ≤ A*R.mass := mul_le_mul hA.1 ((mul_le_mul_of_nonneg_right hv.1 hf).trans hrows.lower_mass)
        (by apply mul_nonneg _ hf; exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)) hA0
  have hsum := twin_ordinary_prime_sum hpsi hL X
  change (∑ q ∈ Q, ordinaryWeight (log q/L)/(q.totient:ℝ)) ≤ I/(1-10^(-15:ℤ)) at hsum
  have hsum0 : 0 ≤ ∑ q ∈ Q, ordinaryWeight (log q/L)/(q.totient:ℝ) := by
    apply sum_nonneg
    intro q hq
    obtain ⟨_,hp,ha,hb⟩ := mem_filter.mp (mem_filter.mp hq).1
    have hp0 : 0 < (q:ℝ) := by exact_mod_cast hp.pos
    have hx := log_le_log (exp_pos _) ha
    have hy := log_lt_log hp0 hb
    rw [log_exp] at hx hy
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply upperFunction_nonneg
    constructor
    · apply (le_div_iff₀ (by norm_num)).mpr
      linarith only [(div_lt_iff₀ hL0).mpr hy]
    · unfold UpperSieveIntegrals.sieveParameter
      apply (div_le_iff₀ (by norm_num)).mpr
      linarith only [(le_div_iff₀ hL0).mpr hx]
  have hupper : (∑ q ∈ Q, (A/(q.totient:ℝ))*(T q).mass)/2 < 9.0704*scale := by
    calc
      _ ≤ (A*V)*(∑ q ∈ Q, ordinaryWeight (log q/L)/(q.totient:ℝ))/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        rw [mul_sum]; apply sum_le_sum
        intro q hq
        calc
          _ ≤ (A/(q.totient:ℝ))*(V*ordinaryWeight (log q/L)) :=
            mul_le_mul_of_nonneg_left (hrows.upper_mass _ hq) (div_nonneg hA0 (Nat.cast_nonneg _))
          _ = _ := by ring
      _ ≤ (((1+2/L)*X/L)*((1+10^(-10:ℤ))*U/(0.089*L)))*(I/(1-10^(-15:ℤ)))/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul (mul_le_mul hA.2 hv.2 hv0 (by positivity)) hsum hsum0
          (by apply mul_nonneg (by positivity); exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity))
      _ = ((1+2/L)*(1+10^(-10:ℤ))/(2*0.089*(1-10^(-15:ℤ)))*I)*scale := by unfold scale; ring
      _ < _ := mul_lt_mul_of_pos_right hm1 hs
  have hfinite := twin_ordinary_difference X H (exp (0.089*L)) (exp ((1/3)*L)) _ R T
    hB hrows.bounded hrows.outer_bounded hrows.support hrows.outer_support hap hrows.lower hrows.upper
  change A*R.mass-(∑ q ∈ Q, (A/(q.totient:ℝ))*(T q).mass)/2-
    (3/2)*(H:ℝ)*B ≤ _ at hfinite
  change (3/2)*(H:ℝ)*B ≤ E*scale at hBE
  change (11.2273-9.0704-E)*scale < _
  linarith only [hlow,hupper,hBE,hfinite]

theorem twin_sieve_eq_eligible {X : ℕ} {x : ℝ} (hx : x ≤ X) :
    twinSievePrimes X x = eligiblePrimes 2 x := by
  ext p
  rw [mem_eligible]
  simp only [twinSievePrimes, mem_filter, mem_range]
  exact ⟨fun ⟨_,hp,hx,hd⟩ => ⟨⟨hp,hx⟩,hd⟩,
    fun ⟨⟨hp,hpx⟩,hd⟩ => ⟨by exact_mod_cast hpx.trans_le hx,hp,hpx,hd⟩⟩

private theorem level_denominator {L : ℝ} (hL : 0 < L) : L^(7/2:ℝ)=L^3*√L := by
  rw [sqrt_eq_rpow,show (7/2:ℝ)=(3:ℕ)+(1/2:ℝ) by norm_num,rpow_add hL,rpow_natCast]

/-- The canonical Rosser rows (shift `2`) with the level from the length `X`. -/
theorem twin_ordinary_rows_tight (hpsi : IntegratedPsiBound) (X : ℕ) (hX : X ≠ 0)
    {L : ℝ} (hlog : log X = L) (hL : 4600 ≤ L) :
    TwinOrdinaryRows X ⌊0.305*(√X/(L^3*√L))⌋₊ L (canRow 2 (exp (0.089*L)) (0.4786/0.089) false)
      (fun q => canRow 2 (exp (0.089*L)) ((0.4786-log q/L)/0.089) true) := by
  let z := exp (0.089*L)
  let y := exp ((1/3)*L)
  have hN0 : 0 < (X:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX
  have hL0 : 0 < L := by linarith
  have hz : 1 < z := one_lt_exp_iff.mpr (by positivity)
  have hlogz : log z=0.089*L := log_exp _
  have h409 : 409.4 ≤ log z := by rw [hlogz]; linarith
  have hzN : z ≤ X := by
    rw [←exp_log hN0,hlog]; exact exp_le_exp.mpr (by linarith)
  have hsup {d : ℕ} (hd : log d ≤ (0.4786*L+25)/0.9879+15.4) :
      d ≤ ⌊0.305*(√X/(L^3*√L))⌋₊ := by
    have ht := hd.trans_lt (UpperSupport.support_halfline L hL).1
    by_cases hd0 : d=0
    · simp [hd0]
    have hdpos : 0<(d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
    have h305 : -(1.2:ℝ) ≤ log 0.305 := by
      have hlog' := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<200/183)
      have h := log_mul (by norm_num : (3:ℝ)≠0) (by norm_num : (200/183:ℝ)≠0)
      rw [show (3:ℝ)*(200/183)=(0.305:ℝ)⁻¹ by norm_num,log_inv] at h
      linarith [log_three_lt_d9]
    apply Nat.le_floor
    apply (log_le_log_iff hdpos (by positivity)).mp
    rw [log_mul (by norm_num) (by positivity : (√(X:ℝ)/(L^3*√L)) ≠ 0),
      ←level_denominator hL0,log_div (sqrt_pos.mpr hN0).ne' (rpow_pos_of_pos hL0 _).ne',
      log_sqrt hN0.le,log_rpow hL0,hlog]
    linarith
  have hQ {q : ℕ} (hq : q ∈ twinOuterPrimes X z y) :
      q.Prime ∧ ¬q∣2 ∧ z ≤ q ∧ 1 ≤ (0.4786-log q/L)/0.089 := by
    obtain ⟨hq,hnd⟩ := mem_filter.mp hq
    obtain ⟨_,hpr,hz',hy⟩ := mem_filter.mp hq
    have hp0 : (0:ℝ) < q := by exact_mod_cast hpr.pos
    have hu := log_lt_log hp0 hy
    change log (q:ℝ) < log (exp ((1/3)*L)) at hu
    rw [log_exp] at hu
    have h₁ := (div_lt_iff₀ hL0).mpr hu
    exact ⟨hpr,hnd,hz',(le_div_iff₀ (by norm_num)).mpr (by linarith)⟩
  have hsame := twin_sieve_eq_eligible hzN
  have hind (n : ℕ) : (if survives (twinSievePrimes X z) n then (1:ℝ) else 0) =
      (if ∀ p ∈ eligiblePrimes 2 z, ¬p∣n then (1:ℝ) else 0) := by
    by_cases h : survives (twinSievePrimes X z) n
    · have h' : ∀ p ∈ eligiblePrimes 2 z, ¬p∣n := by simpa only [survives,←hsame] using h
      rw [ite_eq_left h,ite_eq_left h']
    · have h' : ¬∀ p ∈ eligiblePrimes 2 z, ¬p∣n := by simpa only [survives,←hsame] using h
      rw [ite_eq_right h,ite_eq_right h']
  refine ⟨canRow_bounded 2 z _ false,fun _ _ => canRow_bounded 2 z _ true,?_,?_,?_,?_,?_,?_⟩
  · intro d hd
    obtain ⟨hpos,hcop,_⟩ := canRow_arithmetic 2 z _ false d hd
    have hs := canRow_support (tail_prod hpsi) 2 z (0.4786/0.089) false even_two h409 hz
      (by norm_num) d hd
    rw [hlogz,show (0.4786/0.089)*(0.089*L)=0.4786*L by ring] at hs
    exact ⟨mem_Icc.mpr ⟨hpos,hsup hs⟩,hcop⟩
  · intro q hq d hd
    obtain ⟨hpr,hnd,hzq,hpar⟩ := hQ hq
    obtain ⟨hd0,hcop,hsmall⟩ := canRow_arithmetic 2 z _ true d hd
    have hqd : q.Coprime d := hpr.coprime_iff_not_dvd.mpr
      (fun h => (not_lt_of_ge hzq) (hsmall q hpr h))
    have hs := canRow_support (tail_prod hpsi) 2 z _ true even_two h409 hz hpar d hd
    rw [hlogz,show ((0.4786-log q/L)/0.089)*(0.089*L)=0.4786*L-log q by field_simp] at hs
    have hs' := UpperSupport.distinguished_prime_support _ _ _
      (log_nonneg (by exact_mod_cast hpr.one_le : (1:ℝ)≤q)) hs
    rw [←log_mul (by exact_mod_cast hpr.ne_zero) (by exact_mod_cast hd0.ne'),←Nat.cast_mul] at hs'
    exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hpr.pos hd0,hsup hs'⟩,
      Nat.Coprime.mul_left (hpr.coprime_iff_not_dvd.mpr hnd) hcop,hqd,hsmall⟩
  · intro p _
    exact (canRow_pointwise 2 z (0.4786/0.089) (p+2)).1.trans_eq (hind _).symm
  · intro q _ p _
    exact (hind _).trans_le (canRow_pointwise 2 z ((0.4786-log q/L)/0.089) (p+2)).2
  · exact actualMeanRow_lower_mass 2 z _ (by norm_num)
  · intro q hq
    exact actualMeanRow_upper_mass 2 z _ (hQ hq).2.2.2

/-- Twin analogue of `UpperBranchFlexible.ordinary_with_error`. -/
theorem twin_ordinary_with_error (hpsi : IntegratedPsiBound) (X : ℕ) (hX : X ≠ 0)
    {L : ℝ} (hlog : log X = L) (hL : 4600 ≤ L) (κ E : ℝ) (hκ : 0≤κ) (hE : 0≤E)
    (hnum : 1.5*0.305*κ ≤ 0.74*67.8*E)
    (hap : ∀ d ∈ Finset.Icc 1 ⌊0.305*(√X/(L^3*√L))⌋₊, d.Coprime 2 →
      |((twinProgressionPrimes X d).card:ℝ)-((twinOrdinaryPrimes X).card:ℝ)/(d.totient:ℝ)| ≤
        κ*√X*L) :
    (11.2273-9.0704-E)*(Manuscript.singularSeries 2*X/L^2) <
      ((twinSurvivors X (exp (0.089*L))).card:ℝ) -
      (∑ q ∈ mediumPrimes X (exp (0.089*L)) (exp ((1/3)*L)),
        (((twinSurvivors X (exp (0.089*L))).filter (fun m => q∣m)).card:ℝ))/2 := by
  have hN0 : 0 < (X:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX
  have hL0 : 0<L := by linarith
  have hA := twin_card_bounds hpsi X (hlog ▸ hL)
  rw [hlog] at hA
  apply twin_ordinary_from_rows_budget hpsi X _ hX hlog hL _ E
    (mul_nonneg (mul_nonneg hκ (sqrt_nonneg _)) hL0.le) _ hA hap _ _
    (twin_ordinary_rows_tight hpsi X hX hlog hL)
  have hs : 67.8 ≤ √L := by nlinarith [sq_sqrt hL0.le,sqrt_nonneg L]
  have hu := UpperErrors.singularSeries_gt 2
  have hlS := sqrt_pos.mpr hL0
  have hfactor : 1.5*0.305*κ/√L ≤ E*Manuscript.singularSeries 2 := by
    apply (div_le_iff₀ hlS).mpr
    exact hnum.trans (by
      calc
        _ = (0.74*E)*67.8 := by ring
        _ ≤ (Manuscript.singularSeries 2*E)*√L := mul_le_mul
          (mul_le_mul_of_nonneg_right hu.le hE) hs (by norm_num) (mul_nonneg (by linarith) hE)
        _ = _ := by ring)
  calc
    _ ≤ (3/2)*(0.305*(√X/(L^3*√L)))*(κ*√X*L) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)) (by positivity)
    _ = (1.5*0.305*κ/√L)*(X/L^2) := by
      field_simp; ring_nf; rw [sq_sqrt hN0.le]; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hfactor (div_nonneg hN0.le (sq_nonneg L))
      convert h using 1; ring

end TwinSections
