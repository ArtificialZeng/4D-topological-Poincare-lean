import UnitTorusAngularFamily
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


theorem actual_chosen_unit_torus_angular_section : unitTorusAngularChosenTarget := unitTorusAngularChosenTarget_holds

theorem actual_chosen_unit_torus_angular_section_literal :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    let negative := T.sign 1 v j
    let c := ieMarkedChart T v hT j
    ∀ (cap : ℂ → ieSet T v) (hc : ContMDiff IPlane JFour ∞ cap)
      (theta0 : Circle) (a : ℝ) (U : Set (ieSet T v))
      (E : PolarRoom cap c theta0 (betaPt negative : ℂ) a U) (m : ℤ) (caller : ℝ)
      (C0 : SmoothNormalCoordinateData cap hc disk)
      (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
      (_Mat : UnitCapRelativeNormalMatchingData C0 L Sec.sigma),
      Nonempty (UnitCapTorusAngularData L Sec) := actual_chosen_unit_torus_angular_section

theorem actual_unit_family_torus_angular_extension : unitTorusAngularFamilyTarget := unitTorusAngularFamilyTarget_holds

theorem actual_unit_family_torus_angular_extension_literal :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    let negative := T.sign 1 v j
    let c := ieMarkedChart T v hT j
    ∀ (cap : ℂ → ieSet T v) (hc : ContMDiff IPlane JFour ∞ cap)
      (theta0 : Circle) (a : ℝ) (U : Set (ieSet T v))
      (E : PolarRoom cap c theta0 (betaPt negative : ℂ) a U) (caller : ℝ)
      (M : MarkedBoundaryFrame cap c (betaPt negative : ℂ))
      (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
      (F : UnitCommonOrientationFamilyData Dold.coordinates E caller),
      ∃ _Repair : UnitRelativeIntegerData M Dold F,
        let m := F.common.s*Dold.winding.value
        ∃ A : UnitCapTorusAngularData (F.L m) (F.Sec m),HasNonzeroExtension A.sigmaAngular := actual_unit_family_torus_angular_extension

theorem actual_unit_torus_angular_extension : unitTorusAngularPrimitiveTarget := unitTorusAngularPrimitiveTarget_holds

theorem actual_unit_torus_angular_extension_literal :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    let negative := T.sign 1 v j
    let c := ieMarkedChart T v hT j
    ∀ (cap : ℂ → ieSet T v) (hc : ContMDiff IPlane JFour ∞ cap)
      (_himm : ∀ z∈disk,Injective (mfderiv IPlane JFour cap z))
      (_oldHint : ∀ z∈disk,JFour.IsInteriorPoint (cap z))
      (theta0 : Circle) (a : ℝ) (U : Set (ieSet T v))
      (_hU : ∀ x∈U,JFour.IsInteriorPoint x)
      (E : PolarRoom cap c theta0 (betaPt negative : ℂ) a U) (caller : ℝ)
      (M : MarkedBoundaryFrame cap c (betaPt negative : ℂ))
      (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma),
      0<caller → 0<a →
      (∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,(betaPt negative : ℂ))) →
      ∃ (F : UnitCommonOrientationFamilyData Dold.coordinates E caller)
        (_Repair : UnitRelativeIntegerData M Dold F),
        let m := F.common.s*Dold.winding.value
        ∃ A : UnitCapTorusAngularData (F.L m) (F.Sec m),HasNonzeroExtension A.sigmaAngular := actual_unit_torus_angular_extension

end Poincare4D.ActualUnitCapTorusAngularExtension
#print axioms Poincare4D.ActualUnitCapTorusAngularExtension.actual_chosen_unit_torus_angular_section
#print axioms Poincare4D.ActualUnitCapTorusAngularExtension.actual_unit_family_torus_angular_extension
#print axioms Poincare4D.ActualUnitCapTorusAngularExtension.actual_unit_torus_angular_extension
