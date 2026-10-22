import ZeroMatchedCore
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

variable {B : ProtectedGenericDisk W.collar F N}

/-- The sign is computed from actual patch derivatives and matched coordinates. -/
def matchedSign {theta : WholeBoundarySection B} {e:Lens ≃ₜ ClosedDisk}
    {he:BoundaryComparison e} {Dold:WholeBoundaryIntegerData B e he theta}
    {room:NativeRoom A E W F N B} {Ui:Set X} {τ ε:ℝ} {m:ℤ}
    (J:MatchedInsertion B theta e he Dold room Ui τ ε m) : ℤ :=
  orientationSign (ActualIntegerNativeQuotientTransition.actualTransition (matchedPatch J)
    J.integer.diskCoordinates J.integer.disk_baseSet J.integer.disk_linear
    ActualIntegerNativeBoundaryIndex.originalCorner)

/-- All choices are made at common room/scales and compared to the SAME old frame.
The sign equality is proved by the actual unchanged anchor, not assumed. -/
theorem matchedSign_common {theta : WholeBoundarySection B} {e:Lens ≃ₜ ClosedDisk}
    {he:BoundaryComparison e} {Dold:WholeBoundaryIntegerData B e he theta}
    {room:NativeRoom A E W F N B} {Ui:Set X} {τ ε:ℝ}
    (J:∀ m:ℤ,MatchedInsertion B theta e he Dold room Ui τ ε m) (m n:ℤ) :
    matchedSign (J m)=matchedSign (J n) := by
  exact integerCommonOrientationTarget_holds room τ ε (fun k=>(J k).disk.beta)
    (fun k=>matchedPatch (J k)) Dold.integer.diskCoordinates
    (fun k=>(J k).integer.diskCoordinates) (fun k=>(J k).integer.disk_baseSet)
    (fun k=>(J k).integer.disk_linear) (fun k=>(J k).matching)
    m n ActualIntegerNativeBoundaryIndex.originalCorner ActualIntegerNativeBoundaryIndex.originalCorner

/-- One integer frequency cancels the original integer. This is a single actual
patch choice, not iteration through a changed collar. -/
theorem cancelling_frequency {theta : WholeBoundarySection B} {e:Lens ≃ₜ ClosedDisk}
    {he:BoundaryComparison e} {Dold:WholeBoundaryIntegerData B e he theta}
    {room:NativeRoom A E W F N B} {Ui:Set X} {τ ε:ℝ}
    (J:∀ m:ℤ,MatchedInsertion B theta e he Dold room Ui τ ε m) :
    ∃ m:ℤ,integerWinding Dold.integer.loop+matchedSign (J m)*m=0 := by
  let s:ℤ := matchedSign (J 0)
  let m:ℤ := -s*integerWinding Dold.integer.loop
  refine ⟨m,?_⟩
  rw [matchedSign_common J m 0]
  have hs:s=1 ∨ s= -1 := by
    dsimp [s,matchedSign,orientationSign]
    split <;> simp
  change integerWinding Dold.integer.loop+s*(-s*integerWinding Dold.integer.loop)=0
  rcases hs with hs|hs <;> simp [hs]

#print axioms matchedSign_common
#print axioms cancelling_frequency
end Poincare4D.ActualOriginalZeroPrescribedFraming
