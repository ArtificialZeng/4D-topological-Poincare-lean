import GeometryNeighborhoodTarget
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



theorem bottom_bounds (room : NativeRoom A E W F N B) {τ ε : ℝ} {U : Set X}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V) (u : unitInterval) :
    time τ ε ((u:ℝ),0)∈Icc (0:ℝ) 1 ∧
    endpointRoom E≤time τ ε ((u:ℝ),0) ∧ time τ ε ((u:ℝ),0)≤1-endpointRoom E ∧
    |time τ ε ((u:ℝ),0)-1/2|<room.delta := by
  have hq : ((u:ℝ),(0:ℝ))∈rectangle := ⟨u.property,⟨le_rfl,by norm_num⟩⟩
  obtain ⟨hfit,_,_,⟨w,hw,heq⟩,_,_⟩ := hf.2.2.2.2.2.2 _ hq
  have he : w=(0,time τ ε ((u:ℝ),0)) := by
    apply lowerRibbonSource.injective
    simpa only [oldSource,mul_zero] using heq
  rw [he] at hw
  have hm : endpointRoom E≤E.edges.F.width/16 := min_le_right _ _
  exact ⟨⟨by linarith [hw.2.1,E.edges.F.width_pos],by linarith [hw.2.2,E.edges.F.width_pos]⟩,
    by linarith [hw.2.1,E.edges.F.width_pos,hm],
    by linarith [hw.2.2,E.edges.F.width_pos,hm],hfit⟩

theorem actual_bottom_lift (theta : WholeBoundarySection B)
    (hlit : ActualTwistedWholePrescribedSection.LiteralTheta theta)
    (room : NativeRoom A E W F N B) {τ ε : ℝ} {U : Set X}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (bt : ∀ u : unitInterval,time τ ε ((u:ℝ),0)∈Icc (0:ℝ) 1)
    (u : unitInterval) :
    theta.lift (lowerFrontier ⟨time τ ε ((u:ℝ),0),bt u⟩)=
      tangentSpaceCast JFour
        (room.chart (affine τ ε (straightBaseline ((u:ℝ),0))))
        (B.beta (frontierBase (lowerFrontier ⟨time τ ε ((u:ℝ),0),bt u⟩)))
        (theta.sign • mfderiv sourceModel JFour room.chart
          (affine τ ε (straightBaseline ((u:ℝ),0))) ClosedBoundaryTwistPatch.e1) := by
  let t : unitInterval := ⟨time τ ε ((u:ℝ),0),bt u⟩
  have hb := bottom_bounds room hf u
  have hx : affine τ ε (straightBaseline ((u:ℝ),0))=![time τ ε ((u:ℝ),0),0,0,0] := by
    ext i;fin_cases i <;> simp [affine,straightBaseline,time]
  rw [hx]
  rw [ActualTwistedWholePrescribedSection.literal_lower_middle theta hlit t hb.2.1 hb.2.2.1]
  have hn : room.sphere.normal=canonicalNativeNormal γL :=
    funext (ActualTwistedWholePrescribedSection.canonical_normal_equal room)
  rw [←hn]
  obtain ⟨ha,hv⟩ := room.canonical_lift (time τ ε ((u:ℝ),0)) hb.2.2.2
  rw [map_smul,←hv,ActualTwistedWholePrescribedSection.cast_transport]
  rfl
end Poincare4D.ActualRelativeTwistGeometry
