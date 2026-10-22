import RectangleTransitionHomotopy
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativePatchBoundaryIndex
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




open ActualNativeQuotientTransition ActualTwistWholeBoundaryIndex ActualIntegerFramingObstruction

/-- No loop nonvanishing, transition or winding-success premise is accepted. -/
theorem nativeBoundaryLaws_holds (room : NativeRoom A E W F N B) (τ ε : ℝ) (sg : Bool)
    (d : ℂ→X) (G : PatchDisk room τ ε sg d)
    (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (he : e.baseSet=univ) (hlin : e.IsLinear ℝ)
    (h0 : 1/4<τ) (h1 : τ<3/4) (ht : flatTime τ=1/4) (hp : 0<deriv flatTime τ) :
    nativeBoundaryLaws room τ ε sg d G e he hlin h0 h1 := by
  obtain ⟨b,hb,m,hm,hw⟩ := same_tau_model_boundaries τ h0 h1 ht hp
  let L := actualTransition G e he hlin
  have hc : Continuous (fun p : rectangle × ℂ => L p.1 p.2) :=
    actualTransition_continuous G e he hlin
  let c := varyingLinearLoop L hc (boundaryBase b) (m sg)
  refine ⟨L,rfl,hc,?_,actualTransition_value G e he hlin,b,hb,
    (fun z=>(boundaryBase b z).property),c,?_,?_⟩
  · exact inverse_family_continuous L hc
  · intro z
    change L (boundaryBase b z) (m sg z).val=
      nativeValue G e (boundaryBase b z) ClosedBoundaryTwistPatch.e1
    rw [hm sg z]
    exact (actualTransition_value G e he hlin (boundaryBase b z) ClosedBoundaryTwistPatch.e1).symm
  · exact (varyingLinearLoop_winding L hc (patchCenter τ h0 h1) (boundaryBase b) (m sg)).trans
      (congrArg (fun k : ℤ=>orientationSign (L (patchCenter τ h0 h1))*k) (hw sg))

theorem nativePatchBoundaryIndexTarget_holds : nativePatchBoundaryIndexTarget (B:=B) := by
  intro room τ ε sg d hd hr hi G e he hlin h0 h1 ht hp
  exact nativeBoundaryLaws_holds room τ ε sg d G e he hlin h0 h1 ht hp

theorem originalNativePatchBoundaryIndexTarget_holds :
    originalNativePatchBoundaryIndexTarget (X:=X) (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) := by
  intro A γL γR E W F N B U hU hc
  obtain ⟨room,τ,ε,η,χ,V,D,β,h0,h1,ht,hp,hf,hins,hall⟩ :=
    selected_original_native_transition (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b)
      A γL γR E W F N B U hU hc
  refine ⟨room,τ,ε,η,χ,V,D,β,h0,h1,ht,hp,hf,hins,?_⟩
  intro sg
  obtain ⟨G,_htransition⟩ := hall sg
  refine ⟨G,?_⟩
  intro e he hlin
  exact nativeBoundaryLaws_holds room τ ε sg (β sg) G e he hlin h0 h1 ht hp
end Poincare4D.ActualNativePatchBoundaryIndex
