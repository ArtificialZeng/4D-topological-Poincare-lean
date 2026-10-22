import UniformInsertionCore

/-! Exact raw uniform fitting / insertion propositions. Frozen before proofs.
No successful room, fitted map, frame, orientation or Euler equation is an input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerUniformFitting
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFrequencyTwistPatch ActualGlobalBoundaryTwistInsertion
open ActualOriginalDiskIsolation ActualIntegerGlobalInsertionSpec
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Exact raw proposition, with no additional arguments. -/
theorem exact_raw_consumer : originalUniformInsertionTarget :=
  originalUniformInsertionTarget_holds

/-- Expanded original native telescope: common parameters precede every integer. -/
theorem original_uniform_expanded_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set ActualBoundaryTwistStrip.Plane)
    (B : ProtectedGenericDisk W.collar F N) (U : Set X),
    IsOpen U → A.arcs.leftExtension (1/2)∈U →
    ∃ (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε : ℝ),
      room.chart ActualNativeTwistRoom.center=B.beta p0 ∧
      collarReadout room ∧ IsOpen Ui ∧ B.beta p0∈Ui ∧ Ui⊆U ∧
      Disjoint Ui (B.beta '' (complexLens \ sourcePatch room.delta)) ∧
      1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧ 0<ε ∧
      ∀ m : ℤ, ∃ (η : ℝ) (V D Vg : Set ActualBoundaryTwistStrip.Plane),
        multiFittingLaws room Ui τ ε m V ∧
        multiInsertionLaws room Ui τ ε η m V D Vg := originalUniformInsertionTarget_holds

#print axioms exact_raw_consumer
#print axioms original_uniform_expanded_consumer
end Poincare4D.ActualIntegerUniformFitting
