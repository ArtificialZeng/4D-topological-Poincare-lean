import SheetCrossingTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSheetCrossingTransversalitySpec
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





/-- Reuse, rather than regenerate, BOTH existing exact model derivatives. -/
theorem actualSheetReading_eq (sg : Bool) : actualSheetReading sg=sheetReading := by
  cases sg
  · rfl
  · change sheetReadingPlus=sheetReading
    exact sheetReadingPlus_eq

theorem existingModelCrossingTarget_holds : existingModelCrossingTarget := by
  intro sg τ ht hp
  rw [actualSheetReading_eq]
  exact ⟨crossing_derivative ht,crossing_bijective ht hp⟩

/-- A literal SAME-fitting consumer of the missing new native theorem.
The missing producer remains an explicit function argument, not an axiom. -/
theorem same_fitting_native_crossing_consumer
    (hlocal : nativeSheetCrossingTarget (A:=A) (E:=E) (W:=W) (F:=F) (N:=N) (B:=B))
    (room : NativeRoom A E W F N B) (U : Set X) (τ ε : ℝ)
    (V : Set ActualBoundaryTwistStrip.Plane)
    (h0 : 1/4<τ) (h1 : τ<3/4) (ht : flatTime τ=1/4) (hp : 0<deriv flatTime τ)
    (hf : fittingData room U τ ε V) (hn : nativeLaws room τ ε V)
    (hg : originalGermLaws room τ ε V) :
    ∃ (η : ℝ) (D : Set ActualBoundaryTwistStrip.Plane),
      insertionLaws room τ ε η (negativeCutoff η) V D (replacement room τ ε η D) ∧
      NativeOriginalSheetCrossing room τ ε (replacement room τ ε η D) := by
  obtain ⟨η,hη,D,hD,hrect,hKD,hDV,hsource⟩ := extension_domain room hf
  exact ⟨η,D,actual_insertion_laws room hf hn hg hη hD hrect hKD hDV hsource,
    hlocal room U τ ε η V D h0 h1 ht hp hf hn hη hD hrect⟩

#print axioms actualSheetReading_eq
#print axioms existingModelCrossingTarget_holds
#print axioms same_fitting_native_crossing_consumer
end Poincare4D.ActualSheetCrossingTransversalitySpec
