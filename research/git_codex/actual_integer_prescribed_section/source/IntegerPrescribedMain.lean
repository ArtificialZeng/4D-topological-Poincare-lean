import IntegerPrescribedBottom

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualIntegerPrescribedSection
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

open ActualIntegerFrequencyTwistPatch ActualIntegerFrequencyQuotient
open ActualGlobalBoundaryTwistInsertion ClosedBoundaryTwistPatch ActualBoundaryTwistStrip EndpointFlatTwistStrip

variable {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}

theorem whole_prescribed_nonzero (theta : WholeBoundarySection B) (hlit : LiteralTheta theta)
    (room : NativeRoom A E W F N B) {U : Set X} {τ ε η : ℝ} {m : ℤ}
    {V D Vg : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room U τ ε m V)
    (hil : multiInsertionLaws room U τ ε η m V D Vg)
    (hbeta : B'.beta=multiReplacement room τ ε η D m) (p : Frontier) :
    (Submodule.Quotient.mk (transportedPrescribedLift B B' theta p) :
      DiskNormalQuotient B'.beta (frontierBase p)) ≠0 := by
  by_cases hp : (frontierBase p:ℂ)∈relativeStrip τ ε
  · obtain ⟨u,rfl⟩ := inside_frontier_bottom room hf p hp
    exact bottom_prescribed_nonzero theta hlit room hf hil hbeta u
  · exact ActualTwistedWholePrescribedSection.quotient_nonzero_germ
      B'.beta B.beta (frontierBase p)
      ((insertionGeometry room hf hil hbeta).outside_germ _
        (by simpa only [complexLens,mem_preimage,frontierBase,planeCoordinates.apply_symm_apply]
          using ActualGlobalBoundaryTwistInsertion.lens_closed.frontier_subset p.property) hp)
      (theta.lift p) (theta.nonzero p)

theorem whole_native_continuous (theta : WholeBoundarySection B)
    (room : NativeRoom A E W F N B) {U : Set X} {τ ε η : ℝ} {m : ℤ}
    {V D Vg : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room U τ ε m V)
    (hil : multiInsertionLaws room U τ ε η m V D Vg)
    (hbeta : B'.beta=multiReplacement room τ ε η D m) :
    Continuous (fun p : Frontier =>
      (⟨B'.beta (frontierBase p),transportedPrescribedLift B B' theta p⟩ : TangentBundle JFour X)) :=
  native_cast_continuous _ _ (fun p => ((insertionGeometry room hf hil hbeta).boundary_value p).symm)
    _ theta.native_continuous

theorem integerPrescribedSectionTarget_holds :
    integerPrescribedSectionTarget (A:=A) (E:=E) (W:=W) (F:=F) (N:=N) := by
  intro B B' theta hlit room U τ ε η m V D Vg hf hil hbeta
  exact ⟨{
    whole_nonzero := whole_prescribed_nonzero theta hlit room hf hil hbeta
    whole_continuous := native_frontier_quotient_continuous B'.beta _
      (whole_native_continuous theta room hf hil hbeta) }⟩

/-- The actual changed disk is constructed from the native insertion clauses,
not accepted as a separate successful replacement-map premise. -/
def integerReplacementDisk (room : NativeRoom A E W F N B) {U : Set X} {τ ε η : ℝ}
    {m : ℤ} {V D Vg : Set ActualBoundaryTwistStrip.Plane}
    (hil : multiInsertionLaws room U τ ε η m V D Vg) : InsertedDisk (X:=X) := by
  rcases hil with ⟨hη,hD,hrectD,hKD,hDV,hVgeq,hVgo,hRectVg,hVgV,
    hSourceSmooth,hInvSmooth,hInvSource,hSourceInv,hCompact,hChart,hlen,
    hSmooth,hRank,hInterior,hBoundary,hOutside,hGerm,hC0,hC1,
    hEq,hModelGerm,hInvChart,hDeriv,hInc,hFinite,hZero⟩
  exact ⟨multiReplacement room τ ε η D m,hSmooth,hRank,hInterior⟩

theorem integerReplacementSectionTarget_holds :
    integerReplacementSectionTarget (A:=A) (E:=E) (W:=W) (F:=F) (N:=N) := by
  intro B theta hlit room U τ ε η m V D Vg hf hil
  let B' := integerReplacementDisk room hil
  exact ⟨B',rfl,integerPrescribedSectionTarget_holds B B' theta hlit room U τ ε η m V D Vg hf hil rfl⟩

#print axioms integerPrescribedSectionTarget_holds
#print axioms integerReplacementSectionTarget_holds
end Poincare4D.ActualIntegerPrescribedSection
