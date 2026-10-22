import UniformInsertionCore
import IntegerPrescribedMain
import GeneralRelativeMatchingMain
import IntegerCommonOrientationCore
import IntegerTraceTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualOriginalZeroPrescribedFraming
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ActualImmersionSelfPairs ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger ActualNativeTwistRoom ActualNativeTwistFitting
open ActualFramingCoordinateNaturality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}


variable {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}


open ActualPrescribedFramingConsumerSpec ActualIntegerGlobalInsertionSpec

open ActualIntegerPrescribedSection ActualGeneralRelativeMatching
open ActualIntegerUniformFitting ActualIntegerNativeRatioTraces
open ActualIntegerNativeQuotientTransition ActualIntegerCommonOrientation
open ActualOriginalDiskIsolation EndpointFlatTwistStrip

/-- Actual output data, before requiring zero: every map and coordinate system is
constructed from the original insertion. No successful data of this type is a raw input. -/
structure MatchedInsertion (B : ProtectedGenericDisk W.collar F N)
    (theta : WholeBoundarySection B) (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (Dold : WholeBoundaryIntegerData B e he theta)
    (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε : ℝ) (m : ℤ) where
  eta : ℝ
  V : Set ActualBoundaryTwistStrip.Plane
  domain : Set ActualBoundaryTwistStrip.Plane
  Vg : Set ActualBoundaryTwistStrip.Plane
  disk : InsertedDisk (X:=X)
  fitting : multiFittingLaws room Ui τ ε m V
  insertion : multiInsertionLaws room Ui τ ε eta m V domain Vg
  same_map : disk.beta=multiReplacement room τ ε eta domain m
  prescribed : IntegerPrescribedData B disk theta
  integer : ActualIntegerFramingData disk.beta disk.smooth ActualWholeWhitneyBoundarySection.complexLens
    (sameSourceDiskHomeo e) (integerInsertedSigma prescribed e he)
  matching : ∀ z:ActualWholeWhitneyBoundarySection.complexLens,z.val∉relativePatchInterior τ ε →
    ∀ v:TangentSpace JFour (B.beta z),
      (Dold.integer.diskCoordinates ⟨z,Submodule.Quotient.mk v⟩).2=
      (integer.diskCoordinates ⟨z,Submodule.Quotient.mk
        (tangentSpaceCast JFour (B.beta z) (disk.beta z) v)⟩).2

/-- Output at the chosen frequency. The section is the literal transported OLD
prescribed class, on every point of the actual physical frontier. -/
structure ZeroPrescribedCorrection (B : ProtectedGenericDisk W.collar F N)
    (theta : WholeBoundarySection B) (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (Dold : WholeBoundaryIntegerData B e he theta)
    (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε : ℝ) (m : ℤ)
    extends MatchedInsertion B theta e he Dold room Ui τ ε m where
  winding_zero : integerWinding integer.loop=0
  extension : HasNonzeroExtension (integerInsertedSigma prescribed e he)
  whole_extension : ∃ sec : ∀ z:ActualWholeWhitneyBoundarySection.complexLens,DiskNormalQuotient disk.beta z,
    Continuous (fun z:ActualWholeWhitneyBoundarySection.complexLens => (⟨z,sec z⟩ : NormalTotal disk.beta ActualWholeWhitneyBoundarySection.complexLens)) ∧
    (∀ z,sec z≠0) ∧ ∀ p:Frontier,
      sec (frontierBase p)=(Submodule.Quotient.mk
        (transportedPrescribedLift B disk theta p) : DiskNormalQuotient disk.beta (frontierBase p))

/-- Original native data only. The room/scales are common to all integer
frequencies. The selected replacement, its literal prescribed section, full-vector
OLD-coordinate matching, zero winding and actual continuous extension are outputs.
No global post-insertion ledger, new whole collar, embedding, or DET is claimed. -/
def originalZeroPrescribedFramingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set ActualBoundaryTwistStrip.Plane) (B : ProtectedGenericDisk W.collar F N)
    (theta : WholeBoundarySection B), LiteralTheta theta →
    ∀ (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
      (Dold : WholeBoundaryIntegerData B e he theta) (U : Set X),
    IsOpen U → A.arcs.leftExtension (1/2)∈U →
    ∃ (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε : ℝ),
      room.chart ActualNativeTwistRoom.center=B.beta p0 ∧ collarReadout room ∧
      IsOpen Ui ∧ B.beta p0∈Ui ∧ Ui⊆U ∧
      Disjoint Ui (B.beta '' (ActualWholeWhitneyBoundarySection.complexLens \ sourcePatch room.delta)) ∧
      1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧ 0<ε ∧
      (∀ n:ℤ,∃ (η:ℝ) (V D Vg:Set ActualBoundaryTwistStrip.Plane),
        multiFittingLaws room Ui τ ε n V ∧ multiInsertionLaws room Ui τ ε η n V D Vg) ∧
      ∃ m:ℤ,Nonempty (ZeroPrescribedCorrection B theta e he Dold room Ui τ ε m)

#print axioms originalZeroPrescribedFramingTarget
end Poincare4D.ActualOriginalZeroPrescribedFraming
