import CompatibleActualTransport
import CompatibleFromActualFree

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNormalizedPrescribedCompatibleData
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion
open OriginalRawGenericWhitneyFilling ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualFinitePlumbingRooms ActualRelativeGermFinite ActualGlobalPlumbingCompatibility
open ActualTriangularPlumbingIsotopy

open ActualSelectedTriangularNormalization ActualSelectedPrescribedSigns
open ActualSourceNormalTransport ActualFrameFromThickening

variable {X:Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d:ℂ→X} {S O:Set ℂ} {u:∀z:ℂ,TangentSpace JFour (d z)}

/-- Original selected geometry internally produces both source changes,
transports their SAME actual map, then fills every canonical compatible field.
Neither an old compatible packet nor a desired new frame is an input. -/
theorem normalizedPrescribedCompatibleTarget_holds : normalizedPrescribedCompatibleTarget := by
  intro X _ _ _ _ d hd S hS _ hi O u hu Tn P δ ρ hδ hρ hρT hsrc J oX
  obtain ⟨a,b,η,ha,haδ,hb,hbρ,hη,N,Z,s,ε,hs,hsa,hsb,hsη,hε,hεs,M,A,
    hpath,hleft,hright,hchart,hcollision⟩:=
    orientedSelectedTriangularTarget_holds X d hd S hS hi O u hu Tn P δ ρ hδ hρ hρT hsrc J oX
  refine ⟨a,b,η,ha,haδ,hb,hbρ,hη,N,Z,s,ε,hs,hsa,hsb,hsη,hε,hεs,M,A,
    hpath,hleft,hright,hchart,hcollision,?_⟩
  obtain ⟨E,hEΩ,hEρ,hEH,hcols,V,hV,hfront,hVE,hfixed,hHeq,hveq⟩:=
    transported_second_stage hd hS hi hu Tn Z A
  obtain ⟨G,hGE,hGH,hGΩ,hGρ,hGρε,hGδ,hGδε,hjets,htrans⟩:=
    compatible_from_actual_free hd P E δ ε hδ hε hsrc
      (fun i=>decide (normalDet (J i).left_jet.change<0))
      (by
        intro i p hp
        rw [hEH]
        exact hleft i p hp)
      (by
        intro i p hp
        rw [hEH]
        exact hright i p hp)
  exact ⟨E,hEΩ,hEρ,hEH,hcols,V,hV,hfront,hVE,hfixed,hHeq,hveq,
    G,hGE,hGH.trans hEH,hGΩ,hGρ,hGρε,hGδ,hGδε,hjets,htrans⟩

end Poincare4D.ActualNormalizedPrescribedCompatibleData
#print axioms Poincare4D.ActualNormalizedPrescribedCompatibleData.normalizedPrescribedCompatibleTarget_holds
