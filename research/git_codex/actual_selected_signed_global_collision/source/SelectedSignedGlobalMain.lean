import SignedCollisionGlobalCore

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSelectedSignedGlobalCollision
open ActualSelectedTriangularNormalization ActualRelativeGermFinite
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion
open OriginalRawGenericWhitneyFilling ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualFinitePlumbingRooms ActualGlobalPlumbingCompatibility
open ActualTriangularPlumbingIsotopy ActualPrescribedGlobalCollisions

/-- All source changes, signed core formulas, and global localization are
produced internally from the exact original selected Tn/P/J data. -/
theorem selectedSignedGlobalTarget_holds : selectedSignedGlobalTarget := by
  intro X _ _ _ _ d hd S hS _ hi O u hu Tn P δ ρ hδ hρ hρT hsrc J oX
  obtain ⟨a,b,η,ha,haδ,hb,hbρ,hη,N,Z,s,ε,hs,hsa,hsb,hsη,hε,hεs,M,A,
    hpath,hleft,hright,hchart,hcollision⟩ :=
    orientedSelectedTriangularTarget_holds X d hd S hS hi O u hu Tn P δ ρ
      hδ hρ hρT hsrc J oX
  refine ⟨a,b,η,ha,haδ,hb,hbρ,hη,N,Z,s,ε,hs,hsa,hsb,hsη,hε,hεs,M,A,
    hpath,hleft,hright,hchart,hcollision,?_⟩
  exact global_signed_of_local Tn P (secondStageChange Z.K A.K 1)
    (fun z=>(secondStageChange_axis Z A 1 z).1) hi hS ε hε
    (fun i=>decide (normalDet (J i).left_jet.change<0)) hcollision

end Poincare4D.ActualSelectedSignedGlobalCollision
#print axioms Poincare4D.ActualSelectedSignedGlobalCollision.selectedSignedGlobalTarget_holds
