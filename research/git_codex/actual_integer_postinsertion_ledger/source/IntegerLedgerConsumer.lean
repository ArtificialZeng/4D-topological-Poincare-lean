import IntegerLedgerAssembly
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
theorem exact_native_target_consumer :
    nativeIntegerSheetCrossingTarget (A:=A) (E:=E) (W:=W) (F:=F) (N:=N) (B:=B) :=
  nativeIntegerSheetCrossingTarget_holds

theorem exact_retained_raw_consumer :
    retainedIntegerLedgerCrossingTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) :=
  retainedIntegerLedgerCrossingTarget_holds

theorem expanded_native_raw_consumer :
  ∀ (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane),
    multiFittingLaws room Ui τ ε m V →
    multiInsertionLaws room Ui τ ε η m V D Vg →
    NativeIntegerOriginalSheetCrossings room τ ε m (multiReplacement room τ ε η D m) := by
  exact nativeIntegerSheetCrossingTarget_holds

theorem expanded_original_retained_raw_consumer :
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ→CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set ActualBoundaryTwistStrip.Plane) (B : ProtectedGenericDisk W.collar F N)
    (f g : C(CleanSphereArcs.SphereTwo,X))
    (mate : ActualIntersection f g ≃ ActualIntersection f g)
    (sign : ActualIntersection f g→ℤ)
    (P : PositiveIndex sign→LiftedSmoothPair JFour f g)
    (Dold : PositiveIndex sign→C(ClosedDisk,X)),
    SignedFamilyGeometry f g mate sign (fun p=>(P p).smooth.pair) Dold →
    ∀ p : PositiveIndex sign,
    A.arcs.leftExtension=(P p).smooth.leftExtension →
    A.arcs.rightExtension=(P p).smooth.rightExtension →
    (∀ u,g u=normalSlice Q S b (cellBoundary3Sphere.symm u)) →
    ∀ U : Set X, IsOpen U → A.arcs.leftExtension (1/2)∈U → ∀ m : ℤ,
    ∃ (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε η : ℝ)
      (V D Vg : Set ActualBoundaryTwistStrip.Plane),
      room.chart ActualNativeTwistRoom.center=B.beta ActualOriginalDiskIsolation.p0 ∧
      collarReadout room ∧ IsOpen Ui ∧ B.beta ActualOriginalDiskIsolation.p0∈Ui ∧ Ui⊆U ∧
      Disjoint Ui (B.beta '' (complexLens \ sourcePatch room.delta)) ∧
      Disjoint Ui (range (normalSlice Q S b)) ∧
      1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      multiFittingLaws room Ui τ ε m V ∧
      multiInsertionLaws room Ui τ ε η m V D Vg ∧
      integerPostInsertionLedger room τ ε m (multiReplacement room τ ε η D m) ∧
      InjOn (multiReplacement room τ ε η D m) (planeCoordinates ⁻¹' frontier lens) ∧
      NativeIntegerOriginalSheetCrossings room τ ε m (multiReplacement room τ ε η D m) := by
  exact retainedIntegerLedgerCrossingTarget_holds
theorem fully_expanded_original_retained_ledger_consumer :
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ→CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set ActualBoundaryTwistStrip.Plane) (B : ProtectedGenericDisk W.collar F N)
    (f g : C(CleanSphereArcs.SphereTwo,X))
    (mate : ActualIntersection f g ≃ ActualIntersection f g)
    (sign : ActualIntersection f g→ℤ)
    (P : PositiveIndex sign→LiftedSmoothPair JFour f g)
    (Dold : PositiveIndex sign→C(ClosedDisk,X)),
    SignedFamilyGeometry f g mate sign (fun p=>(P p).smooth.pair) Dold →
    ∀ p : PositiveIndex sign,
    A.arcs.leftExtension=(P p).smooth.leftExtension →
    A.arcs.rightExtension=(P p).smooth.rightExtension →
    (∀ u,g u=normalSlice Q S b (cellBoundary3Sphere.symm u)) →
    ∀ U : Set X, IsOpen U → A.arcs.leftExtension (1/2)∈U → ∀ m : ℤ,
    ∃ (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε η : ℝ)
      (V D Vg : Set ActualBoundaryTwistStrip.Plane),
      room.chart ActualNativeTwistRoom.center=B.beta ActualOriginalDiskIsolation.p0 ∧
      collarReadout room ∧ IsOpen Ui ∧ B.beta ActualOriginalDiskIsolation.p0∈Ui ∧ Ui⊆U ∧
      Disjoint Ui (B.beta '' (complexLens \ sourcePatch room.delta)) ∧
      Disjoint Ui (range (normalSlice Q S b)) ∧
      1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      multiFittingLaws room Ui τ ε m V ∧
      multiInsertionLaws room Ui τ ε η m V D Vg ∧
      (
      (∀ p∈selfPairs B.beta complexLens,
        p.1∉sourceMap τ ε '' rectangle ∧ p.2∉sourceMap τ ε '' rectangle) ∧
      EqOn (multiReplacement room τ ε η D m) B.beta (complexLens \ (sourceMap τ ε '' rectangle)) ∧
      (∀ q∈rectangle, ∀ z∈complexLens,
        ((multiReplacement room τ ε η D m) (sourceMap τ ε q)=B.beta z ↔
          z=sourceMap τ ε q ∧ multiPatch m q=straightBaseline q)) ∧
      selfPairs (multiReplacement room τ ε η D m) complexLens=selfPairs B.beta complexLens ∧
      (∀ p∈selfPairs B.beta complexLens, (multiReplacement room τ ε η D m) =ᶠ[𝓝 p.1] B.beta ∧ (multiReplacement room τ ε η D m) =ᶠ[𝓝 p.2] B.beta) ∧
      NativeSelfTransverse (multiReplacement room τ ε η D m) complexLens ∧
      selfTriples (multiReplacement room τ ε η D m) complexLens=∅ ∧ (selfPairs (multiReplacement room τ ε η D m) complexLens).Finite ∧
      (∀ z∈planeCoordinates ⁻¹' frontier lens, ∀ y∈complexLens, (multiReplacement room τ ε η D m) z=(multiReplacement room τ ε η D m) y → z=y) ∧
      (∀ z∈complexLens, (multiReplacement room τ ε η D m) z∈range (normalSlice O T a) ↔
        B.beta z∈range (normalSlice O T a) ∨ z∈sourceMap τ ε '' addedSource m) ∧
      (∀ z∈sourceMap τ ε '' addedSource m, B.beta z∉range (normalSlice O T a)) ∧
      (∀ z∈complexLens, (multiReplacement room τ ε η D m) z∈range (normalSlice Q S b) ↔ B.beta z∈range (normalSlice Q S b))
    ) ∧
      InjOn (multiReplacement room τ ε η D m) (planeCoordinates ⁻¹' frontier lens) ∧
      (
      ∀ q ∈ addedSource m,
        let z := sourceMap τ ε q;
        let p := room.sphere.chart (time τ ε q, ε/2);
        ∃ h : normalSlice O T a p = (multiReplacement room τ ε η D m) z,
          IsCompl (mfderiv IPlane JFour (multiReplacement room τ ε η D m) z).range
            (((ActualImmersionSelfPairs.tangentTransport h).toContinuousLinearMap.comp
              (mfderiv ActualNativeTwistRoom.sphereModel JFour (normalSlice O T a) p)).range)
    ) := by
  exact retainedIntegerLedgerCrossingTarget_holds
#print axioms fully_expanded_original_retained_ledger_consumer

#print axioms exact_native_target_consumer
#print axioms exact_retained_raw_consumer
#print axioms expanded_native_raw_consumer
#print axioms expanded_original_retained_raw_consumer
end Poincare4D.ActualIntegerPostInsertionLedger
