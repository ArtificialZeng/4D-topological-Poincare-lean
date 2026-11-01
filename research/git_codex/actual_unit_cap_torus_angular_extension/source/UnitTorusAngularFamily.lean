import UnitTorusAngularCore
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapTorusAngularExtension
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualOriginalSameCapBoundaryFrame ActualOriginalMarkedTorusLongitude
open ActualTruncatedThirdCoreIncidence (betaPt)
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualUnitCapRelativeNormalMatching ActualSmoothNormalTrivialization ActualNormalQuotientBundle
open ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming
open ActualUnitCapCommonOrientation ActualUnitCapRelativeIntegerChange

/-- SAME F, real common orientation retained; exact repair frequency only. -/
theorem unitTorusAngularFamilyTarget_holds : unitTorusAngularFamilyTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let c := ieMarkedChart T v hT j
  dsimp only
  intro cap hc theta0 a U E caller M Dold F
  obtain ⟨Repair⟩ := actual_unit_relative_integer_family (ieSet T v) cap hc c theta0
    (betaPt (T.sign 1 v j) : ℂ) a U E caller M Dold F
  obtain ⟨A⟩ := unitTorusAngularChosenTarget_holds T hT w cap hc theta0 a U E
    (F.common.s*Dold.winding.value) caller Dold.coordinates
    (F.L (F.common.s*Dold.winding.value)) (F.Sec (F.common.s*Dold.winding.value))
    (F.Match (F.common.s*Dold.winding.value))
  exact ⟨Repair,A,A.extension_iff.mpr Repair.repaired_section⟩

/-- Genuine primitive original-c repair factory; no F/Repair/extension success input. -/
theorem unitTorusAngularPrimitiveTarget_holds : unitTorusAngularPrimitiveTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let c := ieMarkedChart T v hT j
  dsimp only
  intro cap hc himm oldHint theta0 a U hU E caller M Dold hcaller ha hcol
  have hsource : ∀ u : Circle,((u : ℂ),(betaPt (T.sign 1 v j) : ℂ))∈c.source := fun u=>
    ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus T hT v j
      (ActualCassonMarkedNullityNextSpec.unit_mem_annulus u (betaPt (T.sign 1 v j)))
  obtain ⟨F,⟨Repair⟩⟩ := actual_unit_prescribed_section_repair (ieSet T v) cap hc himm oldHint c theta0
    (betaPt (T.sign 1 v j) : ℂ) a U hU E caller M Dold hcaller ha hcol hsource
  obtain ⟨A⟩ := unitTorusAngularChosenTarget_holds T hT w cap hc theta0 a U E
    (F.common.s*Dold.winding.value) caller Dold.coordinates
    (F.L (F.common.s*Dold.winding.value)) (F.Sec (F.common.s*Dold.winding.value))
    (F.Match (F.common.s*Dold.winding.value))
  exact ⟨F,Repair,A,A.extension_iff.mpr Repair.repaired_section⟩
end Poincare4D.ActualUnitCapTorusAngularExtension
#print axioms Poincare4D.ActualUnitCapTorusAngularExtension.unitTorusAngularFamilyTarget_holds
#print axioms Poincare4D.ActualUnitCapTorusAngularExtension.unitTorusAngularPrimitiveTarget_holds
