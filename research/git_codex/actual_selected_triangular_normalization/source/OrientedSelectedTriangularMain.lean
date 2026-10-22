import OrientedSelectedTriangularTarget
import SelectedTriangularMain
import SelectedPrescribedSignsCore

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSelectedTriangularNormalization
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion
open OriginalRawGenericWhitneyFilling ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualFinitePlumbingRooms ActualRelativeGermFinite ActualGlobalPlumbingCompatibility
open ActualTriangularPlumbingIsotopy

/-- The actual ambient orientation supplies the common sign for the SAME J.
The first and second source changes are exactly those of the sign-free theorem. -/
theorem orientedSelectedTriangularTarget_holds : orientedSelectedTriangularTarget := by
  intro X _ _ _ _ d hd S hS _ hi O u hu Tn P δ ρ hδ hρ hρT hsrc J oX
  obtain ⟨a,b,η,ha,haδ,hb,hbρ,hη,N,Z,s,ε,hs,hsa,hsb,hsη,hε,hεs,M,A,
    hpath,hleft,hright,hchart,hcollision⟩ :=
    selectedTriangularNormalizationTarget_holds X d hd S hS O u Tn P δ ρ
      hδ hρ hρT hsrc J
  have hsign := ActualSelectedPrescribedSigns.selectedPrescribedSignsTarget_holds
    X d hd S hi O u hu Tn P δ ρ J oX
  refine ⟨a,b,η,ha,haδ,hb,hbρ,hη,N,Z,s,ε,hs,hsa,hsb,hsη,hε,hεs,M,A,
    hpath,?_,?_,?_,?_⟩
  · intro i p hp
    simpa only [ActualOrientedPlumbingSigns.reflection_planeTwist] using hleft i p hp
  · intro i p hp
    rw [hright i p hp,←(hsign i).2.1,ActualOrientedPlumbingSigns.reflection_planeTwist]
  · intro i p hp
    have h := hchart i p hp
    simpa only [←(hsign i).2.1,ActualOrientedPlumbingSigns.reflection_planeTwist] using h
  · intro i p hp q hq
    rw [hcollision i p hp q hq,(hsign i).2.2 p.1 p.2]

end Poincare4D.ActualSelectedTriangularNormalization
#print axioms Poincare4D.ActualSelectedTriangularNormalization.orientedSelectedTriangularTarget_holds
