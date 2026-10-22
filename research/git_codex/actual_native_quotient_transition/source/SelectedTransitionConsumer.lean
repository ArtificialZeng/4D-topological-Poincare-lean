import RawTransitionConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeQuotientTransition
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualWholeBoundaryInteger
open ActualGlobalBoundaryTwistInsertion ActualNormalQuotientBundle ActualImmersionNormalFrame ActualWholePatchQuotient
open ActualPrescribedFramingConsumerSpec ActualFramingCoordinateNaturality Bundle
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




/-- Stronger SAME original-data consumer retaining all selected zero parameters. -/
theorem selected_original_native_transition :
∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set ActualBoundaryTwistStrip.Plane)
    (B : ProtectedGenericDisk W.collar F N) (U : Set X), IsOpen U → A.arcs.leftExtension (1/2)∈U →
    ∃ (room : NativeRoom A E W F N B) (τ ε η : ℝ) (χ : ℝ→ℝ)
      (V D : Set ActualBoundaryTwistStrip.Plane) (β : Bool→ℂ→X),
      1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      fittingData room U τ ε V ∧ insertionLaws room τ ε η χ V D β ∧
      ∀ sg, ∃ G : PatchDisk room τ ε sg (β sg),
        ∀ (e : Trivialization ℂ (π ℂ (NormalFiber (β sg) complexLens))),
          e.baseSet=univ → e.IsLinear ℝ → transitionLaws G e := by
  intro A γL γR E W F N B U hU hc
  obtain ⟨room,τ,ε,η,χ,V,D,β,h0,h1,ht,hp,hf,hn,hg,hins⟩ :=
    globalBoundaryTwistInsertionTarget_holds (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b)
      A γL γR E W F N B U hU hc
  refine ⟨room,τ,ε,η,χ,V,D,β,h0,h1,ht,hp,hf,hins,?_⟩
  rcases hins with ⟨hη,hχ,hχsmooth,hχrange,hχone,hχzero,hsmooth,his,hinv,hsinv,
    hD,hrect,hKD,hDV,hKcompact,hsource,hlensside,hβ⟩
  intro sg
  rcases hβ sg with ⟨hds,hlocal,hval,hboundary,hgerms,hoff,hr,hi,hder⟩
  let G : PatchDisk room τ ε sg (β sg) := {
    epsilon_pos := hf.1
    source_mem := by
      intro q hq
      change oldSource τ ε q∈lens
      exact (hf.2.2.2.2.2.2 q hq).2.2.2.2.1
    chart_mem := fun q hq=>(hf.2.2.2.2.1 q (hf.2.2.1 hq)).2 sg
    point_eq := hval
    derivative_eq := hder }
  refine ⟨G,?_⟩
  intro e he hlin
  exact nativeQuotientTransitionTarget_holds room τ ε sg (β sg) hds hr hi G e he hlin
end Poincare4D.ActualNativeQuotientTransition
