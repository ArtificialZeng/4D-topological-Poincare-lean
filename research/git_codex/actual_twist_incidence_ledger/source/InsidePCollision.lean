import ModelBaselineIntersection
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTwistIncidenceLedger
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting ActualOriginalDiskIsolation ActualTwistInsertionDispatch
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings
open ActualTwistIncidenceNextSpec
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}


theorem original_source_baselineCoordinate (τ ε : ℝ) (q : ActualBoundaryTwistStrip.Plane) :
    baselineCoordinate (planeCoordinates.symm (oldSource τ ε q))=affine τ ε (straightBaseline q) := by
  rw [affine_baseline]
  simp [baselineCoordinate,oldSource]

theorem insidePCollisionTarget_holds :
    insidePCollisionTarget (A:=A) (E:=E) (W:=W) (F:=F) (N:=N) (B:=B) := by
  intro room U τ ε V hf sg q hq z hz
  rw [collar_collision_iff room hf sg q (hf.2.2.1 hq) z hz]
  constructor
  · intro heq
    have he : ε≠0 := hf.1.ne'
    have h1 : (patch sg q) 1=0 := by
      have hh := congrArg (fun x : ActualBoundaryTwistStrip.Four=>x 1) heq
      have hm : ε*(patch sg q) 1=0 := by simpa [affine,baselineCoordinate] using hh
      exact (mul_eq_zero.mp hm).resolve_left he
    have h3 : (patch sg q) 3=0 := by
      have hh := congrArg (fun x : ActualBoundaryTwistStrip.Four=>x 3) heq
      have hm : ε*(patch sg q) 3=0 := by simpa [affine,baselineCoordinate] using hh
      exact (mul_eq_zero.mp hm).resolve_left he
    have hb := (modelBaselineIntersectionTarget_holds sg q).mp ⟨h1,h3⟩
    refine ⟨?_,hb⟩
    apply baselineCoordinate_injective
    exact heq.symm.trans ((congrArg (affine τ ε) hb).trans (original_source_baselineCoordinate τ ε q).symm)
  · rintro ⟨rfl,hb⟩
    rw [hb,original_source_baselineCoordinate]
end Poincare4D.ActualTwistIncidenceLedger
