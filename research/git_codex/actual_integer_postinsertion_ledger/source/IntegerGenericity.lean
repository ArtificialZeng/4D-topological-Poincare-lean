import IntegerSelfPairs
import NativeCrossing
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerPostInsertionLedger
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
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings

open ActualIntegerLedgerNextSpec ActualIntegerGlobalInsertion
open ActualTwistIncidenceLedger ActualGlobalPostInsertionLedger ActualPostInsertionSelfpairSpec
open ActualTwistInsertionDispatch ActualNativeSheetCrossing ActualSheetCrossingTransversalitySpec
theorem integer_replacement_genericity (room : NativeRoom A E W F N B) (m : ℤ) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : multiFittingLaws room U τ ε m V)
    (hg : originalGermLaws room τ ε V)
    (hdis : Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)))
    (hη : 0<η) (hDV : D⊆V) (hrect : rectangle⊆D)  :
    NativeSelfTransverse (multiReplacement room τ ε η D m) complexLens ∧
    selfTriples (multiReplacement room τ ε η D m) complexLens=∅ ∧
    (selfPairs (multiReplacement room τ ε η D m) complexLens).Finite ∧
    (∀ z∈planeCoordinates ⁻¹' frontier lens,∀ y∈complexLens,
      multiReplacement room τ ε η D m z=multiReplacement room τ ε η D m y → z=y) := by
  have hp := integer_replacement_selfPairs room m hf hg hdis hη hDV hrect
  have hgerms := integer_replacement_old_pair_germs room m hf hg hdis hη hDV
  refine ⟨nativeSelfTransverse_of_pair_germs hp B.transverse hgerms,
    no_triples_of_selfPairs hp B.no_triples,?_,?_⟩
  · rw [hp]; exact B.pairs_finite
  · intro z hz y hy he
    by_cases hzy : z=y
    · exact hzy
    · have hzL : z∈complexLens := ActualCollarImmersionBridge.isCompact_lens.isClosed.frontier_subset hz
      have hold : (z,y)∈selfPairs B.beta complexLens := by rw [←hp]; exact ⟨hzL,hy,hzy,he⟩
      exact B.boundary_clean z hz y hy hold.2.2.2

#print axioms integer_replacement_genericity
end Poincare4D.ActualIntegerPostInsertionLedger
