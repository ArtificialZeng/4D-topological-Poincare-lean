import IntegerGlobalTarget

/-! Frozen native all-integer insertion target; no proof is asserted by this file.
All fitting witnesses may depend on m. The literal multiPatch, not old Bool patch, is used.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerWholeCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualIntegerFrequencyTwistPatch ActualGlobalBoundaryTwistInsertion
open ActualOriginalDiskIsolation ActualImmersionSelfPairs ActualFiniteTripleExclusion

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


open ActualIntegerGlobalInsertionSpec

/-- Actual new whole collar of the literal integer insertion. All source and
ambient data remain original. WholeCollar retains the full two closed arc
traces and prescribed corner data; no old open ribbon certificate is assumed. -/
def integerWholeCollarTarget : Prop :=
  ∀ (room : NativeRoom A E W F N B) (U : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane),
    multiFittingLaws room U τ ε m V →
    multiInsertionLaws room U τ ε η m V D Vg →
    ∃ C : WholeCollar O T Q S a b A,
      C.map = (fun z => multiReplacement room τ ε η D m (planeCoordinates.symm z)) ∧
      (∀ z ∈ C.neighborhood, JFour.IsInteriorPoint (C.map z)) ∧
      (C.map =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] W.collar.map) ∧
      (C.map =ᶠ[𝓝 ((1 : ℝ), (0 : ℝ))] W.collar.map)

end Poincare4D.ActualIntegerWholeCollar
#print axioms Poincare4D.ActualIntegerWholeCollar.integerWholeCollarTarget
