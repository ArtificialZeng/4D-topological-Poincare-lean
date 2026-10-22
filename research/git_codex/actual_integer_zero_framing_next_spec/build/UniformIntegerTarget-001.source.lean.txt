import IntegerGlobalTarget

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

/-- ONE scale for every integer frequency; each frequency has its own open source room. -/
def uniformCompactFittingTarget : Prop :=
  ∀ (τ : ℝ) (H : Set ActualBoundaryTwistStrip.Four), IsOpen H →
    ActualNativeTwistRoom.center∈H →
    ∃ ε : ℝ, 0<ε ∧ ∀ m : ℤ, ∃ V : Set ActualBoundaryTwistStrip.Plane,
      IsOpen V ∧ rectangle⊆V ∧
      ∀ q∈V, affine τ ε (straightBaseline q)∈H ∧ affine τ ε (multiPatch m q)∈H

/-- Full original-data producer with room, τ and ε outside ∀m. -/
def originalUniformFittingTarget : Prop :=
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
      ∀ m : ℤ, ∃ V : Set ActualBoundaryTwistStrip.Plane,
        multiFittingLaws room Ui τ ε m V

/-- Same original common room/scales, with the real negative cutoff and global
insertion. Its auxiliary negative strip and source domains may depend on m. -/
def originalUniformInsertionTarget : Prop :=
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
        multiInsertionLaws room Ui τ ε η m V D Vg

#print axioms uniformCompactFittingTarget
#print axioms originalUniformFittingTarget
#print axioms originalUniformInsertionTarget
end Poincare4D.ActualIntegerUniformFitting
