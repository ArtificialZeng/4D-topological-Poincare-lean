import RectangleTraces
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeBoundaryRatioTraces
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger
open ActualGlobalBoundaryTwistInsertion ActualNormalQuotientBundle ActualImmersionNormalFrame ActualWholePatchQuotient
open ActualPrescribedFramingConsumerSpec ActualFramingCoordinateNaturality Bundle
open ActualOldBaselineNormalReading ActualNativeQuotientTransition
open ActualTwistWholeBoundaryIndex ActualLoopRatioWinding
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




open ActualNativeRatioTraceSpec

variable {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
  {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {U : Set X}
  {V : Set ActualBoundaryTwistStrip.Plane}

theorem fitted_time_strict (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (q : rectangle) : 0<time τ ε q.val ∧ time τ ε q.val<1 := by
  obtain ⟨p,hp,he⟩ := (G.fitting.2.2.2.2.2.2 q.val q.property).2.2.2.1
  have hep : p=(ε*q.val.2,time τ ε q.val) := lowerRibbonSource.injective he
  have ht : p.2∈Ioo (E.edges.F.width/2) (1-E.edges.F.width/2) := hp.2
  rw [hep] at ht
  constructor <;> linarith [E.edges.F.width_pos,ht.1,ht.2]

theorem bottom_time_bounds (G : RelativeTwistGeometry B B' theta room τ ε sg U V) :
    0<1/2-ε*τ ∧ 1/2+ε*(1-τ)<1 := by
  have h0 := (fitted_time_strict G (bottomRectanglePoint 0)).1
  have h1 := (fitted_time_strict G (bottomRectanglePoint 1)).2
  change 0<1/2+ε*(0-τ) at h0
  change 1/2+ε*(1-τ)<1 at h1
  exact ⟨by linarith,h1⟩

theorem circleFrontier_lower (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (z : Circle) (hz : 0≤z.val.im) : circleFrontier e he z=lowerFrontier (circleTime z) := by
  obtain ⟨w,hw,ht,hs⟩ := he.1 (circleTime z)
  have hwz : w=z := circle_eq_of_time_and_side w z ht (iff_of_true hs hz)
  apply Subtype.ext
  change (e.symm ⟨z.val,sphere_subset_closedBall z.property⟩).val=(lensDiam (circleTime z)).val
  rw [←hwz,←hw,e.symm_apply_apply,ht]

theorem circleFrontier_upper (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (z : Circle) (hz : z.val.im≤0) : circleFrontier e he z=upperFrontier (circleTime z) := by
  obtain ⟨w,hw,ht,hs⟩ := he.2 (circleTime z)
  have hwz : w=z := by
    by_cases hh : 0≤w.val.im
    · have hw0 : w.val.im=0 := le_antisymm hs hh
      have hend := circleTime_eq_of_im_zero w hw0
      rw [ht] at hend
      have hz0 := circleTime_endpoint_im_zero z hend
      exact circle_eq_of_time_and_side w z ht (iff_of_true hh hz0.ge)
    · have hznot : ¬0≤z.val.im := by
        intro hzpos
        have hz0 : z.val.im=0 := le_antisymm hz hzpos
        have hend := circleTime_eq_of_im_zero z hz0
        have hw0 := circleTime_endpoint_im_zero w (ht ▸ hend)
        exact hh hw0.ge
      exact circle_eq_of_time_and_side w z ht (iff_of_false hh hznot)
  apply Subtype.ext
  change (e.symm ⟨z.val,sphere_subset_closedBall z.property⟩).val=(lensUpper (circleTime z)).val
  rw [←hwz,←hw,e.symm_apply_apply,ht]


theorem upperFrontier_outside (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (t : unitInterval) : (frontierBase (upperFrontier t)).val∉relativePatchInterior τ ε := by
  rintro ⟨q,hq,he⟩
  have hrect : q∈rectangle := ⟨⟨hq.1.le,hq.2.1.le⟩,⟨hq.2.2.1,hq.2.2.2.le⟩⟩
  have hp : oldSource τ ε q=(upperFrontier t).val := by
    have h := congrArg planeCoordinates he
    simpa only [sourcePoint,frontierBase,planeCoordinates.apply_symm_apply] using h
  have ht : time τ ε q=(t:ℝ) := congrArg Prod.fst hp
  by_cases hv : 0<q.2
  · have hi := (G.fitting.2.2.2.2.2.2 q hrect).2.2.2.2.2 hv
    rw [hp] at hi
    exact (upperFrontier t).property.2 hi
  · have hv0 : q.2=0 := le_antisymm (le_of_not_gt hv) hq.2.2.1
    have hy := congrArg Prod.snd hp
    change edgeScale (time τ ε q)*(ε*q.2)=(t:ℝ)*(1-(t:ℝ)) at hy
    rw [hv0,mul_zero,mul_zero] at hy
    have htime := fitted_time_strict G ⟨q,hrect⟩
    rw [ht] at htime
    nlinarith [mul_pos htime.1 (sub_pos.mpr htime.2)]

theorem inverseSource_lower (t : unitInterval) :
    inverseSource τ ε (frontierBase (lowerFrontier t)).val=
      ((((t:ℝ)-1/2)/ε+τ),0) := by
  simp [inverseSource,frontierBase,lowerFrontier,lensDiam,WholeWhitneyCollar.diam,lowerRibbonSource]

theorem lower_sourcePoint (hε : 0<ε) (t : unitInterval) :
    sourcePoint τ ε ((((t:ℝ)-1/2)/ε+τ),0)=(frontierBase (lowerFrontier t)).val := by
  rw [←inverseSource_lower (τ:=τ) (ε:=ε) t]
  exact source_inverse hε _

theorem lowerFrontier_outside (hε : 0<ε) (t : unitInterval)
    (ht : (((t:ℝ)-1/2)/ε+τ)≤0 ∨ 1≤(((t:ℝ)-1/2)/ε+τ)) :
    (frontierBase (lowerFrontier t)).val∉relativePatchInterior τ ε := by
  rw [←lower_sourcePoint hε t,sourcePoint_patchInterior_iff hε]
  rcases ht with h|h <;> intro hh <;> linarith [hh.1,hh.2.1]
end Poincare4D.ActualNativeBoundaryRatioTraces
