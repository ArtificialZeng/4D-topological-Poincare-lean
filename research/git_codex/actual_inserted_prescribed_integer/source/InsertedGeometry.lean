import InsertedFrontierCover
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualInsertedPrescribedInteger
open ActualTwistedWholePrescribedSection ActualNativeTwistFitting
open ActualWholeBoundaryInteger ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualWhitneyCircle
open ActualWholeWhitneyBoundarySection ActualImmersionNormalFrame ActualNormalQuotientBundle
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualLowerWhitneyRepresentative CanonicalSphereArcNormal
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set (ℝ×ℝ)}
  {B : ProtectedGenericDisk W.collar F N}


local notation "insInverse" => ActualGlobalBoundaryTwistInsertion.inverseSource
local notation "insSource" => ActualGlobalBoundaryTwistInsertion.sourceMap
local notation "insSupport" => ActualGlobalBoundaryTwistInsertion.sourceSupport
local notation "insReplacement" => ActualGlobalBoundaryTwistInsertion.replacement

/-- Open germs on the SAME actual replacement, not a second map or fitting. -/
def replacement_twist_geometry (room : NativeRoom A E W F N B)
    {τ ε η : ℝ} {U : Set X} {V D : Set ActualBoundaryTwistStrip.Plane}
    (hf : fittingData room U τ ε V) (hg : originalGermLaws room τ ε V)
    (hη : 0<η) (hD : IsOpen D) (hKD : insSupport η⊆D) (hDV : D⊆V)
    (hsource : ∀ sg q,q∈D → affine τ ε
      (ActualGlobalBoundaryTwistInsertion.cutPatch
        (ActualGlobalBoundaryTwistInsertion.negativeCutoff η) sg q)∈room.chart.source)
    (sg : Bool) : TwistGeometry room ε τ sg (insReplacement room τ ε η D sg) where
  smooth := ActualGlobalBoundaryTwistInsertion.replacement_smooth room hf.1 hη hg hD hKD hDV hsource sg
  boundary_value p := ActualGlobalBoundaryTwistInsertion.replacement_boundary room hf.1 hg hDV sg _
    (by rw [frontier_coordinate];exact p.property)
  unchanged := unchangedSet τ ε η
  changed := changedSet τ ε η D
  unchanged_open := unchangedSet_open τ ε η
  changed_open := changedSet_open τ ε η hD
  old_germ := unchanged_open_formula room hf.1 hη hg hDV sg
  patch_germ := changed_open_formula room hη sg
  patch_source := changed_open_source room hf hDV sg
  cover := actual_frontier_open_cover room hf hg hη hKD hDV

end Poincare4D.ActualInsertedPrescribedInteger
