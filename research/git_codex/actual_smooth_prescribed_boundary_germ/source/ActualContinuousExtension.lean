import ActualCoefficientMargin
import Mathlib.Topology.TietzeExtension

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSmoothPrescribedBoundaryGerm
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


open ActualPrescribedFramingConsumerSpec


open ActualZeroFramingNextSpec

/-- The original physical Frontier embeds as a CLOSED subset of the actual
complex source. No arbitrary topological disk comparison is made smooth. -/
theorem frontierBase_isClosedEmbedding :
    IsClosedEmbedding (fun p : Frontier=>(frontierBase p).val) :=
  planeCoordinates.symm.toHomeomorph.isClosedEmbedding.comp isClosed_frontier.isClosedEmbedding_subtypeVal

variable {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}
  {theta : WholeBoundarySection B} {room : NativeRoom A E W F N B}
  {τ ε : ℝ} {sg : Bool} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}
variable (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
  {e : Lens ≃ₜ ClosedDisk} {he : BoundaryComparison e}
  (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
    (sameSourceDiskHomeo e) (insertedSigma G e he))

/-- Produce actual global continuous complex coefficients equal to the
original prescribed class on the WHOLE physical Frontier. Zero off Frontier
is allowed; no extension-success or nonzero-extension input is accepted. -/
theorem prescribedCoefficient_continuous_extension :
    ∃ f : C(ℂ,ℂ),∀ p : Frontier,f (frontierBase p)=prescribedCoefficient G D' p := by
  let a : C(Frontier,ℝ) := ⟨fun p=>(prescribedCoefficient G D' p).re,
    Complex.continuous_re.comp (prescribedCoefficient_continuous G D')⟩
  let b : C(Frontier,ℝ) := ⟨fun p=>(prescribedCoefficient G D' p).im,
    Complex.continuous_im.comp (prescribedCoefficient_continuous G D')⟩
  obtain ⟨fr,hr⟩ := a.exists_extension frontierBase_isClosedEmbedding
  obtain ⟨fi,hi⟩ := b.exists_extension frontierBase_isClosedEmbedding
  let f : C(ℂ,ℂ) := ⟨fun z=>(fr z:ℂ)+(fi z:ℂ)*Complex.I,
    (Complex.continuous_ofReal.comp fr.continuous).add
      ((Complex.continuous_ofReal.comp fi.continuous).mul continuous_const)⟩
  refine ⟨f,?_⟩
  intro p
  have hfr : fr (frontierBase p)=(prescribedCoefficient G D' p).re := ContinuousMap.congr_fun hr p
  have hfi : fi (frontierBase p)=(prescribedCoefficient G D' p).im := ContinuousMap.congr_fun hi p
  apply Complex.ext <;> simp [f,hfr,hfi]
end Poincare4D.ActualSmoothPrescribedBoundaryGerm
