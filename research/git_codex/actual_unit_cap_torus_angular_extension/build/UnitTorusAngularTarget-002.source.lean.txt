import OriginalTorusLongitudeMain
import UnitRelativeIntegerMain
import UnitTotalTrivializationBridge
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

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {negative : Bool}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 (betaPt negative : ℂ) a U} {m : ℤ} {caller : ℝ}

/-- The true angular class of SAME modified cap, with only its actual Sec.
No new MarkedBoundaryFrame/old annulus/horizontal/normal2disk is asserted. -/
structure UnitCapTorusAngularData (L : UnitCapIntegerInsertionData E m caller)
    (Sec : UnitCapPrescribedSectionData L) where
  point_eq : ∀ u : Circle,originalTorusAngularCurve c (betaPt negative) u 0=L.capNew (u : ℂ)
  sigmaAngular : ActualBoundarySection L.capNew disk (Homeomorph.refl _)
  value_actual : ∀ u : Circle,sigmaAngular.value u=
    (Submodule.Quotient.mk (tangentTransport (point_eq u)
      (mfderiv 𝓘(ℝ,ℝ) JFour (originalTorusAngularCurve c (betaPt negative) u) 0 1)) :
        DiskNormalQuotient L.capNew (u : ℂ))
  value_signed : ∀ u : Circle,sigmaAngular.value u=originalTorusAngularSign negative • Sec.sigma.value u
  extension_iff : HasNonzeroExtension sigmaAngular ↔ HasNonzeroExtension Sec.sigma

/-- SAME L/Sec/Mat; actual coinduced angular section and extension equivalence. -/
def unitTorusAngularChosenTarget : Prop :=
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
      Nonempty (UnitCapTorusAngularData L Sec)

/-- SAME supplied F, exact repair frequency and internally produced Repair. -/
def unitTorusAngularFamilyTarget : Prop :=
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
        ∃ A : UnitCapTorusAngularData (F.L m) (F.Sec m),HasNonzeroExtension A.sigmaAngular

/-- Actual original chart primitive feeds only; F and Repair are outputs.
Original chart source is supplied internally from the actual annulus theorem. -/
def unitTorusAngularPrimitiveTarget : Prop :=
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
        ∃ A : UnitCapTorusAngularData (F.L m) (F.Sec m),HasNonzeroExtension A.sigmaAngular

end Poincare4D.ActualUnitCapTorusAngularExtension
#print axioms Poincare4D.ActualUnitCapTorusAngularExtension.unitTorusAngularChosenTarget
#print axioms Poincare4D.ActualUnitCapTorusAngularExtension.unitTorusAngularFamilyTarget
#print axioms Poincare4D.ActualUnitCapTorusAngularExtension.unitTorusAngularPrimitiveTarget
