import IntegerGlobalFinal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerLedgerNextSpec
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

/-- Every ACTUAL added intersection, in its ORIGINAL whole sphere tangent plane.
The sphere chart parameter is (time tau epsilon q, epsilon/2), not the unit-frequency midpoint. -/
def NativeIntegerOriginalSheetCrossings (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (m : ℤ) (β : ℂ → X) : Prop :=
  ∀ q ∈ addedSource m,
    let z := sourceMap τ ε q
    let p := room.sphere.chart (time τ ε q, ε/2)
    ∃ h : normalSlice O T a p = β z,
      IsCompl (mfderiv IPlane JFour β z).range
        (((ActualImmersionSelfPairs.tangentTransport h).toContinuousLinearMap.comp
          (mfderiv ActualNativeTwistRoom.sphereModel JFour (normalSlice O T a) p)).range)

/-- Separate derivative consumer of the SAME already produced insertion witnesses.
No desired IsCompl, sheet tangent-plane identification, or crossing success is input. -/
def nativeIntegerSheetCrossingTarget : Prop :=
  ∀ (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane),
    multiFittingLaws room Ui τ ε m V →
    multiInsertionLaws room Ui τ ε η m V D Vg →
    NativeIntegerOriginalSheetCrossings room τ ε m (multiReplacement room τ ε η D m)

/-- RAW original retained-family consumer. BOTH isolations and the actual insertion
are produced internally; no ledger/avoidance/collision/derivative-success input.
The integer binder precedes all fitting witnesses. This task extends the existing
single-m producer, not the independent common-room/all-frequency producer. -/
def retainedIntegerLedgerCrossingTarget : Prop :=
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
      NativeIntegerOriginalSheetCrossings room τ ε m (multiReplacement room τ ε η D m)

#print axioms NativeIntegerOriginalSheetCrossings
#print axioms nativeIntegerSheetCrossingTarget
#print axioms retainedIntegerLedgerCrossingTarget
end Poincare4D.ActualIntegerLedgerNextSpec
