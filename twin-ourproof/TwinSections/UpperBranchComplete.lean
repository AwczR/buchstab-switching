import TwinSections.Assembly
import TwinSections.OrdinaryBranch
import TwinSections.SwitchedFinal
import ChenSections.UpperBranchComplete

/-!
# Twin upper proposition from the integrated ψ bound and GRH prime bounds

Twin versions of `UpperBranchSmallConductor.upper_proposition` and
`UpperBranchComplete.upper_proposition_of_integrated_psi`.

Adapted from Our-Proof, *The global 1+2 Goldbach conjecture*, Shen–Li et al.,
`section-2-3-lean` (used with the authors' consent).
-/

namespace TwinSections

open ChenSections

theorem upper_proposition (hpsi : UpperSupportProof.IntegratedPsiBound)
    (hp : UpperBranchSmallConductor.PrimitivePrimeBounds) : TwinUpperProposition 4600 :=
  twin_upper_of_branches (fun X hL => ordinary_branch hpsi hp X hL)
    (fun X hL => switched_branch hpsi hp X hL)

theorem upper_proposition_of_integrated_psi [GeneralizedRiemannHypothesis]
    (hpsi : UpperSupportProof.IntegratedPsiBound) : TwinUpperProposition 4600 :=
  upper_proposition hpsi UpperBranchComplete.primitive_prime_bounds

end TwinSections
