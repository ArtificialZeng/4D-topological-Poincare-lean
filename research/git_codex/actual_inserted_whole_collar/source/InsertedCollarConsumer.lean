import InsertedCollarAssembly
import OpenRegularRoom
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualInsertedWholeCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting ActualOriginalDiskIsolation ActualTwistInsertionDispatch
open ActualGlobalBoundaryTwistInsertion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings
open ActualSheetCrossingTransversalitySpec ActualNativeTwistRoomFull ActualPostInsertionSelfpairSpec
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




theorem exact_raw_target_consumer :
    ActualInsertedCollarSpec.insertedWholeCollarTarget (A:=A) (E:=E) (W:=W) (F:=F) (N:=N) (B:=B) :=
  insertedWholeCollarTarget_holds

theorem expanded_literal_inserted_collar_consumer :
  ∀ (room : NativeRoom A E W F N B) (U : Set X) (τ ε η : ℝ)
    (V D : Set ActualBoundaryTwistStrip.Plane),
    fittingData room U τ ε V →
    originalGermLaws room τ ε V →
    insertionLaws room τ ε η (negativeCutoff η) V D
      (replacement room τ ε η D) →
    ∀ sg : Bool, ∃ C : WholeCollar O T Q S a b A,
      C.map = (fun z => replacement room τ ε η D sg (planeCoordinates.symm z)) ∧
      (∀ z ∈ C.neighborhood, JFour.IsInteriorPoint (C.map z)) ∧
      (C.map =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] W.collar.map) ∧
      (C.map =ᶠ[𝓝 ((1 : ℝ), (0 : ℝ))] W.collar.map) := by
  exact insertedWholeCollarTarget_holds

theorem exact_same_witness_retained_consumer :
    combinedInsertedWholeCollarTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) :=
  combinedInsertedWholeCollarTarget_holds
#print axioms exact_raw_target_consumer
#print axioms expanded_literal_inserted_collar_consumer
#print axioms exact_same_witness_retained_consumer
end Poincare4D.ActualInsertedWholeCollar
