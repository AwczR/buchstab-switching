import TwinSections.OrdinaryAssembly
import ChenSections.UpperBranchSmallConductor

/-!
# Ordinary twin branch: final estimate

The twin analogue of the ordinary half of
`ChenSections.UpperBranchSmallConductor.upper_proposition` (the estimate `ho`
there): under the integrated ψ bound (RH) and the primitive prime character
bounds (GRH), the ordinary Chen difference of the twin sieve exceeds
`(11.2273 - 9.0704 - 0.0402)·𝔖(2)·X/log² X`.

Adapted from Our-Proof, *The global 1+2 Goldbach conjecture*, Shen–Li et al.,
`section-2-3-lean` (used with the authors' consent).
-/

namespace TwinSections

open Real Finset ChenSections UpperSupport UpperSupportProof UpperProduct
open UpperBranchCharacterLift

/-- The progression estimate for every odd modulus up to the ordinary level. -/
theorem twin_ordinary_AP (hp : UpperBranchSmallConductor.PrimitivePrimeBounds) (X : ℕ)
    (hL : 4600 ≤ log X) :
    ∀ d ∈ Finset.Icc 1 ⌊0.305*(√X/(log X^3*√(log X)))⌋₊, d.Coprime 2 →
      |((twinProgressionPrimes X d).card:ℝ)-((twinOrdinaryPrimes X).card:ℝ)/(d.totient:ℝ)| ≤
        4.4*√X*log X := by
  have hN : X ≠ 0 := by rintro rfl; norm_num at hL
  have hn : 0 < (X:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  intro d hd hc
  obtain ⟨hd0, hdH⟩ := mem_Icc.mp hd
  by_cases h1 : d = 1
  · subst d; simp [twinProgressionPrimes]; positivity
  have h2 : d ≠ 2 := by rintro rfl; exact absurd hc (by decide)
  have hodd : ¬ 2 ∣ d := fun h => by
    have := Nat.dvd_gcd h (dvd_refl 2)
    rw [Nat.Coprime.gcd_eq_one hc] at this
    omega
  have hd2 := UpperBranchWide.modulus_sq_le hL hdH
  have hdN : d ≤ X := by
    exact_mod_cast (show (d:ℝ) ≤ X by
      nlinarith [show (1:ℝ) ≤ d by exact_mod_cast hd0, sq_nonneg ((d:ℝ)-1)])
  let _ : NeZero d := ⟨by omega⟩
  apply twin_AP_of_closed_nonprincipal X d (by omega) hodd hdN hL
  intro χ hχ
  have hh := lifted_at (E:=4.1) hn (by linarith) (by omega) hd2 χ hχ (fun r _ => hp.1 X r hn hL)
  rwa [show (4.1:ℝ)+0.1=4.2 by norm_num] at hh

/-- **Ordinary twin branch.** For a natural length `X` with `log X ≥ 4600`,
`z = exp(0.089 log X)`, `y = exp(log X / 3)`. -/
theorem ordinary_branch (hpsi : IntegratedPsiBound)
    (hp : UpperBranchSmallConductor.PrimitivePrimeBounds) (X : ℕ) (hL : 4600 ≤ Real.log X) :
    (11.2273-9.0704-0.0402) * (Manuscript.singularSeries 2 * X / (Real.log X)^2) <
      ((twinSurvivors X (Real.exp (0.089*Real.log X))).card : ℝ) -
      (∑ q ∈ UpperSupport.mediumPrimes X (Real.exp (0.089*Real.log X)) (Real.exp (Real.log X/3)),
        (((twinSurvivors X (Real.exp (0.089*Real.log X))).filter (fun m => q ∣ m)).card : ℝ))/2 := by
  have hN : X ≠ 0 := by rintro rfl; norm_num at hL
  rw [show Real.log X/3 = (1/3)*Real.log X by ring]
  exact twin_ordinary_with_error hpsi X hN rfl hL 4.4 0.0402 (by norm_num) (by norm_num)
    (by norm_num) (twin_ordinary_AP hp X hL)

end TwinSections
