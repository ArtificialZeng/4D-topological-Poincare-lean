import IntegerNativeCrossings
import SourceOrientationConsumers

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerSignedCrossing
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull
open ActualNativeTwistFitting ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFrequencyTwistPatch ActualGlobalBoundaryTwistInsertion
open ActualIntegerGlobalInsertionSpec ActualIntegerGlobalInsertion
open ActualIntegerLedgerNextSpec ActualIntegerPostInsertionLedger
open ActualTransverseSphereCornerChart
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)}
  {N : Set ActualBoundaryTwistStrip.Plane} {B : ProtectedGenericDisk W.collar F N}

/-- The ORIGINAL tube normal projection differential, composed with the actual
replacement disk differential. Its source orientation is the original complex
source basis (1,I); its target coorientation is the given ordered E2 coordinates
of T. No ambient orientation or selected sphere-chart orientation is invented. -/
def nativeNormalReading (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (β : ℂ → X) (z : ℂ) : ℂ →L[ℝ] E2 :=
  (mfderiv JFour 𝓘(ℝ,E2) (ambientNormal O T) (β z)).comp
    (mfderiv IPlane JFour β z)

def nativeCoorientedDet (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (β : ℂ → X) (z : ℂ) : ℝ :=
  normalDet (nativeNormalReading O T β z 1)
    (nativeNormalReading O T β z Complex.I)

def nativeCoorientedSign (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (β : ℂ → X) (z : ℂ) : ℤ :=
  ((SignType.sign (nativeCoorientedDet O T β z) : SignType) : ℤ)

/-- Actual source and actual original sphere parameter of every new meeting. -/
def actualAddedPair (room : NativeRoom A E W F N B) (τ ε : ℝ)
    (q : ActualBoundaryTwistStrip.Plane) : ℂ × CellBoundary 3 :=
  (sourceMap τ ε q, room.sphere.chart (time τ ε q, ε/2))

/-- A native first-jet and signed intersection producer, on precisely the SAME
insertion witnesses. No sign, transversality, orientation compatibility or
cancellation-success premise is input. -/
def nativeSignedIntegerSheetCrossingTarget : Prop :=
  ∀ (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane),
    multiFittingLaws room Ui τ ε m V →
    multiInsertionLaws room Ui τ ε η m V D Vg →
    let β := multiReplacement room τ ε η D m
    NativeIntegerOriginalSheetCrossings room τ ε m β ∧
    InjOn (actualAddedPair room τ ε) (addedSource m) ∧
    ∀ q ∈ addedSource m,
      β (actualAddedPair room τ ε q).1 ∈ O ∧
      normalSlice O T a (actualAddedPair room τ ε q).2 =
        β (actualAddedPair room τ ε q).1 ∧
      ambientNormal O T (β (sourceMap τ ε q)) = a.val ∧
      (∀ w : ActualBoundaryTwistStrip.Plane,
        nativeNormalReading O T β (sourceMap τ ε q)
          (fderiv ℝ (sourceMap τ ε) q w) =
          (ε * (-Real.pi * (m:ℝ) * deriv flatTime q.1 * w.1)) •
            E.edges.F.P.normal (time τ ε q) +
          (ε * (Real.pi * (m:ℝ) * deriv flatTime q.1 * w.1 / 2 + w.2 / 2)) •
            normalQuarterTurn (E.edges.F.P.normal (time τ ε q))) ∧
      nativeCoorientedDet O T β (sourceMap τ ε q) =
        (-Real.pi * (m:ℝ) * deriv flatTime q.1 /
          (2 * edgeScale (time τ ε q))) *
          normalDet (E.edges.F.P.normal (time τ ε q))
            (normalQuarterTurn (E.edges.F.P.normal (time τ ε q))) ∧
      nativeCoorientedSign O T β (sourceMap τ ε q) =
        -((SignType.sign m : SignType) : ℤ)

/-- The actual finite added ledger has a generally nonzero signed sum.
This does not claim a cardinality formula or cancelability in a group ring. -/
def nativeSignedIntegerLedgerTarget : Prop :=
  ∀ (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane),
    multiFittingLaws room Ui τ ε m V →
    multiInsertionLaws room Ui τ ε η m V D Vg →
    let β := multiReplacement room τ ε η D m
    let K := (added_source_finite m).toFinset
    (∑ q ∈ K, nativeCoorientedSign O T β (sourceMap τ ε q)) =
      -(K.card : ℤ) * ((SignType.sign m : SignType) : ℤ) ∧
    ∀ q ∈ addedSource m, ∀ q' ∈ addedSource m,
      nativeCoorientedSign O T β (sourceMap τ ε q) ≠
        -nativeCoorientedSign O T β (sourceMap τ ε q')

#print axioms nativeSignedIntegerSheetCrossingTarget
#print axioms nativeSignedIntegerLedgerTarget
#check @ActualSourceOrientation.actualSourceOrientationTarget_holds
#check @nativeIntegerSheetCrossingTarget_holds
#check @integerFrequencyIncidenceTarget_holds
#check @normal_quarter_turn_det_pos
#check @ambientNormal_wholeTube
end Poincare4D.ActualIntegerSignedCrossing
