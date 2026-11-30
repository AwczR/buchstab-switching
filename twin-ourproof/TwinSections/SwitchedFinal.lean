import TwinSections.SwitchedAssembly
import TwinSections.SwitchedConductor
import ChenSections.UpperBranchSmallConductor

/-!
# Twin switched branch: final estimate

The twin analogue of the switched half-charge estimate used in
`ChenSections.UpperBranchSmallConductor.upper_proposition` (the `hw` step):
under the integrated ψ bound (RH) and the primitive prime-sum bounds (GRH), the
number of twin switched triples at length `X` is at most
`2·(2.109+0.000007)·𝔖(2)·X/log²X`.

Adapted from Our-Proof, *The global 1+2 Goldbach conjecture*, Shen–Li et al.,
`section-2-3-lean` (used with the authors' consent).
-/

namespace TwinSections
open Real ChenSections ChenSections.UpperSupportProof

theorem switched_branch (hpsi : IntegratedPsiBound)
    (hp : UpperBranchSmallConductor.PrimitivePrimeBounds) (X : ℕ) (hL : 4600 ≤ Real.log X) :
    ((twinSwitchedTriples X (Real.exp (0.089*Real.log X)) (Real.exp (Real.log X/3))).card : ℝ)/2 ≤
      (2.109+0.000007) * (Manuscript.singularSeries 2 * X / (Real.log X)^2) := by
  have hX : X ≠ 0 := by rintro rfl; norm_num at hL
  have hn : 0 < (X:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX
  exact twin_switched_from_row hpsi X hX rfl hL
    (fun _ hx => UpperErrorPrimeCount.prime_count_above_y hpsi hL hx) _ (twin_switched_row X _)
    (twin_block_error_of_small_windows X hn rfl hL _
      (fun d hd => twin_switched_support hpsi X rfl hL d hd)
      (UpperBranchSmallConductor.small_windows hp X hL))

end TwinSections
