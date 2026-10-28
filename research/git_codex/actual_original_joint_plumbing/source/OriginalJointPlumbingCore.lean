import OriginalJointPlumbingTarget
import JointShrinkCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalJointPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly ActualTruncatedThirdCoreIncidence
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalInteriorSelfPlumbing
open ActualOriginalFiniteSelfPlumbing ActualOriginalBoundarySelfCleaning
open ActualOriginalCutOpposingSelfPlumbing ActualOriginalOpposingCleanRadius

/-- Copy the real physical-image atlas; forget ONLY its old-mixed obstacle.
All actual sources, whole-source models and preimage fields remain unchanged. -/
def capAtlasForgetMixed {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {cap g : ℂ → X} {S K : Set ℂ} {Q : FiniteMixedPlumbingFamily cap g S K}
    (R : FiniteSelfPlumbingFamily cap g S K Q) : FiniteSelfAvoidingAtlas cap S ∅ where
  finite_images := R.finite_images
  leftPoint := R.leftPoint
  rightPoint := R.rightPoint
  left_mem := R.left_mem
  right_mem := R.right_mem
  source_distinct := R.source_distinct
  left_value := R.left_value
  right_value := R.right_value
  all_preimages := R.all_preimages
  localData := R.localData
  neighborhoods_disjoint := R.neighborhoods_disjoint
  cells_disjoint := R.cells_disjoint
  source_unions_disjoint := R.source_unions_disjoint
  avoids_obstacle := fun _ => disjoint_empty _
  compact_support := R.compact_support

/-- Keep the actual atlas, weaken cap-image UNION old mixed support avoidance
to ENTIRE cap-image avoidance; no implication to new-Qc support is asserted. -/
def opposingAtlasForgetMixed {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {g : ℂ → X} {C : Set ℂ} {A B : Set X}
    (R : FiniteSelfAvoidingAtlas g C (A∪B)) : FiniteSelfAvoidingAtlas g C A where
  finite_images := R.finite_images
  leftPoint := R.leftPoint
  rightPoint := R.rightPoint
  left_mem := R.left_mem
  right_mem := R.right_mem
  source_distinct := R.source_distinct
  left_value := R.left_value
  right_value := R.right_value
  all_preimages := R.all_preimages
  localData := R.localData
  neighborhoods_disjoint := R.neighborhoods_disjoint
  cells_disjoint := R.cells_disjoint
  source_unions_disjoint := R.source_unions_disjoint
  avoids_obstacle := fun q => (R.avoids_obstacle q).mono Subset.rfl subset_union_left
  compact_support := R.compact_support

/-- Every generic premise is supplied from the SAME actual original ledger.
New joint charts/radii are explicit; old maps/Q/r/Qc/self atlases are retained. -/
theorem originalJointPlumbingCapFromReadyTarget_holds : originalJointPlumbingCapFromReadyTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hg hReady
  rcases hReady with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq⟩
  obtain ⟨Rc⟩ := hFamily
  obtain ⟨Rg⟩ := hOpposingAtlas
  have hJoint := jointFinitePlumbingTarget_holds (ieSet T (T.children 1 w).1)
    cap g hcap hg (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r) Qc
    (capAtlasForgetMixed Rc) (opposingAtlasForgetMixed Rg)
  exact ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,⟨Rc⟩,
    r,hrLo,hrHi,hMixed,hCutClean,⟨Rg⟩,Qc,hCutRec,hFeet,hPairEq,hJoint⟩

end Poincare4D.ActualOriginalJointPlumbing
#print axioms Poincare4D.ActualOriginalJointPlumbing.originalJointPlumbingCapFromReadyTarget_holds
