import TwistGeometryTarget
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeTwistGeometry
open ActualRelativeNormalCoordinates
open ActualInsertedPrescribedInteger
open ActualPrescribedFramingConsumerSpec
open ActualNativeTwistFitting ActualPrescribedFramingConsumerSpec
open ActualSmoothNormalTrivialization ActualSmoothNormalQuotientBundle
open ActualWholeBoundaryInteger ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualWhitneyCircle
open ActualWholeWhitneyBoundarySection ActualImmersionNormalFrame ActualNormalQuotientBundle
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualLowerWhitneyRepresentative CanonicalSphereArcNormal
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set (ℝ×ℝ)}
  {B : ProtectedGenericDisk W.collar F N}



/-- At the lower edge of the actual negative cutoff support, the literal
replacement is the old baseline. The uncut patch has nonzero second coordinate.
Both chart arguments lie in the original chart source, so they cannot agree. -/
theorem replacement_ne_uncut_at_negative_edge
    (room : NativeRoom A E W F N B) {τ ε η : ℝ} {U : Set X}
    {V D : Set ActualBoundaryTwistStrip.Plane}
    (hf : fittingData room U τ ε V) (h0 : 1/4<τ) (h1 : τ<3/4)
    (ht : flatTime τ=1/4) (hη : 0<η)
    (hKD : ActualGlobalBoundaryTwistInsertion.sourceSupport η⊆D) (hDV : D⊆V) :
    ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D false
      (sourcePoint τ ε (τ,-η)) ≠ nativePatch room τ ε false (τ,-η) := by
  let q : ActualBoundaryTwistStrip.Plane := (τ,-η)
  have hs : q∈ActualGlobalBoundaryTwistInsertion.sourceSupport η :=
    ⟨⟨h0.le,h1.le⟩,⟨le_rfl,by dsimp [q];linarith⟩⟩
  have hqD : q∈D := hKD hs
  have hqV : q∈V := hDV hqD
  have hlocal := ActualGlobalBoundaryTwistInsertion.replacement_local room (τ:=τ) (ε:=ε)
    (η:=η) (D:=D) false (z:=sourcePoint τ ε q)
    (by change ActualGlobalBoundaryTwistInsertion.inverseSource τ ε
          (ActualGlobalBoundaryTwistInsertion.sourceMap τ ε q)∈D
        rw [ActualGlobalBoundaryTwistInsertion.inverse_source hf.1]
        exact hqD)
  have hinv : ActualGlobalBoundaryTwistInsertion.inverseSource τ ε (sourcePoint τ ε q)=q :=
    ActualGlobalBoundaryTwistInsertion.inverse_source hf.1 q
  rw [hinv] at hlocal
  change ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D false
      (sourcePoint τ ε q)=room.chart (affine τ ε
        (ActualGlobalBoundaryTwistInsertion.cutPatch
          (ActualGlobalBoundaryTwistInsertion.negativeCutoff η) false q)) at hlocal
  rw [ActualGlobalBoundaryTwistInsertion.cutPatch,
    ActualGlobalBoundaryTwistInsertion.negativeCutoff_zero hη (v:=-η) le_rfl,
    zero_smul,add_zero] at hlocal
  intro heq
  have hchart : room.chart (affine τ ε (straightBaseline q))=
      room.chart (affine τ ε (patch false q)) := hlocal.symm.trans heq
  have harg := room.chart.injOn (hf.2.2.2.2.1 q hqV).1
    ((hf.2.2.2.2.1 q hqV).2 false) hchart
  have hc := congrArg (fun x : ActualBoundaryTwistStrip.Four=>x 1) harg
  have ha : angle τ=Real.pi/2 := by rw [angle,ht];ring
  have ham : amplitude (-η)=-η := amplitude_low (by linarith)
  simp [affine,patch,completePatch,straightBaseline,q,ha,ham,Real.sin_pi_div_two] at hc
  rcases hc with he | hn
  · exact hf.1.ne' he
  · exact hη.ne' hn

/-- Insertion's mandatory support inclusion puts this negative edge in V. -/
theorem not_replacement_full_V_patch
    (room : NativeRoom A E W F N B) {τ ε η : ℝ} {U : Set X}
    {V D : Set ActualBoundaryTwistStrip.Plane}
    (hf : fittingData room U τ ε V) (h0 : 1/4<τ) (h1 : τ<3/4)
    (ht : flatTime τ=1/4) (hη : 0<η)
    (hKD : ActualGlobalBoundaryTwistInsertion.sourceSupport η⊆D) (hDV : D⊆V) :
    ¬EqOn (fun q=>ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D false
      (sourcePoint τ ε q)) (nativePatch room τ ε false) V := by
  intro heq
  apply replacement_ne_uncut_at_negative_edge room hf h0 h1 ht hη hKD hDV
  apply heq
  apply hDV
  apply hKD
  exact ⟨⟨h0.le,h1.le⟩,⟨le_rfl,by linarith⟩⟩
end Poincare4D.ActualRelativeTwistGeometry
