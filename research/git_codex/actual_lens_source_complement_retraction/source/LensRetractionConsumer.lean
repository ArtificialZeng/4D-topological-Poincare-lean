import LensRetractionCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLensSourceComplementRetraction
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualWholeWhitneyBoundarySection ActualGlobalBoundaryTwistInsertion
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


/-- Literal original native fitting consumer. The existing fittingData gives
both ε > 0 and containment of the WHOLE rectangle in the original complexLens. -/
theorem actual_fitting_lens_retraction
    (room : NativeRoom A E W F N B) (τ ε : ℝ) (U : Set X)
    (V : Set ActualBoundaryTwistStrip.Plane) (hf : fittingData room U τ ε V) :
    ∃ R : complexLens → OriginalComplement τ ε,
      Continuous R ∧ ∀ z : OriginalComplement τ ε, R z.val = z := by
  apply lensComplementRetractionTarget_holds τ ε hf.1
  intro q hq
  rcases hf with ⟨_, _, _, _, _, _, hsource⟩
  rcases hsource q hq with ⟨_, _, _, _, hmem, _⟩
  change planeCoordinates (sourceMap τ ε q) ∈ lens
  simpa only [sourceMap, planeCoordinates.apply_symm_apply] using hmem

end Poincare4D.ActualLensSourceComplementRetraction
