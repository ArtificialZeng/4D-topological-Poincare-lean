import UnitAngularTopology
import UnitAngularSection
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

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap} {negative : Bool}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 (betaPt negative : ℂ) a U} {m : ℤ} {caller : ℝ}

/-- Genuine section for SAME Sec/Mat; source is the only generic geometric
input here, internally discharged by the actual original torus consumer. -/
def angularData_of_source (C0 : SmoothNormalCoordinateData cap hc disk)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (Mat : UnitCapRelativeNormalMatchingData C0 L Sec.sigma)
    (hsource : ∀ u : Circle,((u : ℂ),(betaPt negative : ℂ))∈c.source) :
    UnitCapTorusAngularData L Sec where
  point_eq := angular_point_eq L Sec
  sigmaAngular := scaledBoundarySection Mat.integer.diskCoordinates Mat.integer.disk_baseSet
    Mat.integer.disk_linear (originalTorusAngularSign negative) (angular_sign_nonzero negative) Sec.sigma
  value_actual := fun u=>(new_angular_native_class L Sec u (hsource u)).symm
  value_signed := fun _=>rfl
  extension_iff := scaledBoundarySection_extension_iff Mat.integer.diskCoordinates Mat.integer.disk_baseSet
    Mat.integer.disk_linear (originalTorusAngularSign negative) (angular_sign_nonzero negative)
    (angular_sign_square negative) Sec.sigma

theorem unitTorusAngularChosenTarget_holds : unitTorusAngularChosenTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  dsimp only
  intro cap hc theta0 a U E m caller C0 L Sec Mat
  exact ⟨angularData_of_source C0 L Sec Mat (fun u=>
    ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus T hT v j
      (ActualCassonMarkedNullityNextSpec.unit_mem_annulus u (betaPt (T.sign 1 v j))))⟩
end Poincare4D.ActualUnitCapTorusAngularExtension
#print axioms Poincare4D.ActualUnitCapTorusAngularExtension.unitTorusAngularChosenTarget_holds
