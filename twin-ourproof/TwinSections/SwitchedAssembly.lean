import TwinSections.SwitchedRect
import TwinSections.SwitchedProduct

/-!
# Twin switched branch: row assembly and the canonical row

Twin analogues of `ChenSections.UpperBranchSwitchAssembly.switched_from_row` and
of `ChenSections.UpperBranchCanonicalSwitch` (`modEq_indicator`, `switched_row`,
`switched_support`).  The sieve row is the canonical row of the shift `N = 2`
(sifting by odd primes below `y`), the length is `X`, and the singular series
is `𝔖(2)`.

Adapted from Our-Proof, *The global 1+2 Goldbach conjecture*, Shen–Li et al.,
`section-2-3-lean` (used with the authors' consent).
-/

namespace TwinSections
open Real Finset ChenSections ChenSections.UpperSupport ChenSections.UpperSupportProof
open ChenSections.UpperBranchProof ChenSections.UpperBranchRect ChenSections.UpperBranchWeights
open ChenSections.UpperBranchMass ChenSections.UpperMassProof ChenSections.UpperProduct
open scoped Classical

/-- The numerical upper bound for the twin switched half-charge, from a
finite upper row and the per-rectangle column estimates (length `X`). -/
theorem twin_switched_from_row (hpsi : IntegratedPsiBound)
    (X : ℕ) (hX : X ≠ 0) {L : ℝ} (hlog : log X=L) (hL : 4600 ≤ L)
    (hpi : ∀ x : ℝ, exp (L/3) ≤ x → ((primesAtMost x).card:ℝ) ≤ (1+4/L)*x/log x)
    (R : DivisorRow) (hrow : TwinSwitchedRow X L R)
    (hb : ∀ i ∈ occupied X (exp (0.089*L)) (exp (L/3)), twinBlockError X L R.divisors i ≤
        72*(√X/L^6)*√(1.0001*X)+26*(1.0001*X)*L^2*exp (-0.089*L/6)) :
    ((twinSwitchedTriples X (exp (0.089*L)) (exp (L/3))).card:ℝ)/2 ≤
      (2.109+0.000007)*(Manuscript.singularSeries 2*X/L^2) := by
  let z := exp (0.089*L)
  let y := exp (L/3)
  let U := Manuscript.singularSeries 2
  let D := ∑ i ∈ occupied X z y, ((rectPairs X (blockStart z i) (blockEnd z y i) y).card:ℝ)
  let E := ∑ i ∈ occupied X z y, twinBlockError X L R.divisors i
  let I := (∫ u in (0.089:ℝ)..(1/3), log (2-3*u)/(u*(1-u))) + 2/L^2+
       (log ((1/3)/0.089)+2/L^2)*(6*log 1.0001/L+8/L^2)
  let scale := U*X/L^2
  let F := upperFunction (0.474/(1/3))
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < (X:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX
  have hU : 0.74 < U := UpperErrors.singularSeries_gt 2
  have hs : 0 < scale := div_pos (mul_pos (by linarith : 0<U) hN0) (sq_pos_of_pos hL0)
  have hD0 : 0 ≤ D := sum_nonneg (fun i hi => Nat.cast_nonneg _)
  have hF : 0 ≤ F := upperFunction_nonneg (by constructor <;> norm_num [UpperSieveIntegrals.sieveParameter])
  have hfinite := twin_switched_charge X z y (exp_pos _) (eligiblePrimes 2 y) R
    (fun p hp => by
      obtain ⟨⟨hpr,hpy⟩,hnd⟩ := mem_eligible.mp hp
      exact ⟨hpr,hpy,hnd⟩) hrow.bounded hrow.upper
  change ((twinSwitchedTriples X z y).card:ℝ) ≤ R.mass*D+E at hfinite
  have hpairs := UpperBranchPairBudget.rectangular_pair_bound hpsi X hN0 hlog hL hpi
  change D ≤ (1.0001*(1+4/L)*X/L)*I at hpairs
  have hv := (twin_product_from_integratedPsi hpsi y (exp_pos _)
    (by dsimp [y]; rw [log_exp]; linarith)).2
  dsimp [y] at hv
  rw [log_exp,show (1:ℝ)/10^10=10^(-10:ℤ) by norm_num] at hv
  have hmain := (main_budgets L hL).2.2
  rw [show (2.1090:ℝ)=2.109 by norm_num] at hmain
  change (1+10^(-10:ℤ))*F/(2*(1/3))*1.0001*(1+4/L)*I < 2.109 at hmain
  have hmass : R.mass*D/2 ≤ 2.109*scale := by
    calc
      _ ≤ ((1+10^(-10:ℤ))*U/(L/3)*F)*((1.0001*(1+4/L)*X/L)*I)/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul (hrow.mass.trans (mul_le_mul_of_nonneg_right hv hF)) hpairs hD0
          (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)) hF)
      _ = ((1+10^(-10:ℤ))*F/(2*(1/3))*1.0001*(1+4/L)*I)*scale := by unfold scale; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmain.le hs.le
  have herr : E/2 < 0.000007*scale :=
    UpperBranchRectError.total_remainder hN0 hL hU.le (twinBlockError X L R.divisors) hb
  change ((twinSwitchedTriples X z y).card:ℝ)/2 ≤ (2.109+0.000007)*scale
  linarith only [hfinite,hmass,herr]

private theorem twin_modEq_indicator (x s : ℝ) (a b : ℕ) :
    (if twinRectKeep (eligiblePrimes 2 x) (a,b) then (1:ℝ) else 0) ≤
      divisorWeight (canRow 2 x s true).divisors (canRow 2 x s true).coefficient
        (fun d => Nat.ModEq d (a*b) 2) := by
  let m := if a*b ≤ 2 then 2-a*b else a*b-2
  have heq (d : ℕ) : Nat.ModEq d (a*b) 2 ↔ d ∣ m := by
    by_cases h : a*b ≤ 2
    · simpa only [m,ite_eq_left h] using (@Nat.modEq_iff_dvd' d (a*b) 2 h)
    · rw [show m=a*b-2 by simp [m,h],←Nat.modEq_iff_dvd' (by omega : 2≤a*b)]
      exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
  have h := (canRow_pointwise 2 x s m).2
  simpa only [twinRectKeep,heq,DivisorRow.value] using h

/-- The canonical upper row of the shift `2` at level `0.474` is a valid
twin switched row at every length. -/
theorem twin_switched_row (X : ℕ) (L : ℝ) :
    TwinSwitchedRow X L (canRow 2 (exp (L/3)) (0.474/(1/3)) true) :=
  ⟨canRow_bounded 2 _ _ true,fun _ _ v _ => twin_modEq_indicator _ _ v.1 v.2,
    actualMeanRow_upper_mass 2 _ _ (by norm_num)⟩

/-- Support of the canonical twin switched row: odd squarefree moduli below
`√X/L⁶`. -/
theorem twin_switched_support (hpsi : IntegratedPsiBound) (X : ℕ) {L : ℝ}
    (hlog : log X=L) (hL : 4600 ≤ L) (d : ℕ)
    (hd : d ∈ (canRow 2 (exp (L/3)) (0.474/(1/3)) true).divisors) :
    d ∈ Finset.Icc 1 ⌊√X/L^6⌋₊ ∧ Squarefree d ∧ Odd d := by
  have hL0 : 0 < L := by linarith
  obtain ⟨hpos,hcop,_⟩ := canRow_arithmetic 2 _ _ true d hd
  have hoc := canRow_support (tail_prod hpsi) 2 (exp (L/3)) (0.474/(1/3)) true even_two
    (by rw [log_exp]; linarith) (one_lt_exp_iff.mpr (by positivity)) (by norm_num) d hd
  rw [log_exp,show (0.474/(1/3))*(L/3)=0.474*L by ring] at hoc
  have hh := hoc.trans_lt (UpperSupport.support_halfline L hL).2
  have hbound := modulus_below_H X d 6 1.5 (hlog ▸ hL) (by norm_num) (hlog ▸ hh)
  rw [hlog,show L^(6:ℝ)=L^6 by norm_cast] at hbound
  have hodd : Odd d := (Nat.coprime_two_right).mp hcop
  exact ⟨Finset.mem_Icc.mpr ⟨hpos,Nat.le_floor hbound.le⟩,canRow_squarefree 2 _ _ true d hd,hodd⟩

end TwinSections
