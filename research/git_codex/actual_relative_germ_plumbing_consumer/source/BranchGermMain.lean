import BranchGermCore
import SameHPlumbingMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeGermPlumbing
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling ActualPrescribedThickeningNextSpec
open ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing

/-- Relative extension of both original nonlinear branches of the SAME H.
The supplier's exact original domain and prescribed normal jets are retained. -/
theorem sameHPrescribedBranchExtensionsTarget_holds :
    sameHPrescribedBranchExtensionsTarget := by
  intro X _ _ _ _ d hd S hS hi O u hu Tn P hcenters
  obtain ⟨δ,ρ,hδ,hρ,hρr,hcent,hJ⟩ :=
    sameHPrescribedFinitePlumbingTarget_holds X d hd S hS hi O u hu Tn P hcenters
  let J := fun i=>Classical.choice (hJ i)
  refine ⟨δ,ρ,hδ,hρ,hρr,hcent,J,?_⟩
  intro i
  obtain ⟨L⟩ := branch_germ_extension (J i).left i.val.val.1 S hδ hρ
    (J i).left_domain (J i).left_axis (J i).left_center_jet (hcent i).1
  obtain ⟨R⟩ := branch_germ_extension (J i).right i.val.val.2 S hδ hρ
    (J i).right_domain (J i).right_axis (J i).right_center_jet (hcent i).2
  refine ⟨L,R,?_,?_⟩
  · intro p hp
    rw [L.matching p hp]
    exact (J i).left_matches p ((J i).left_domain
      (branchCore_subset_room L.epsilon_delta L.epsilon_rho hp))
  · intro p hp
    rw [R.matching p hp]
    exact (J i).right_matches p ((J i).right_domain
      (branchCore_subset_room R.epsilon_delta R.epsilon_rho hp))

end Poincare4D.ActualRelativeGermPlumbing
#print axioms Poincare4D.ActualRelativeGermPlumbing.sameHPrescribedBranchExtensionsTarget_holds
