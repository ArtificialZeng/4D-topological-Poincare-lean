import SameGPushNativeTarget
import PlumbingNormalQuotients

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGPushOffNativeSign
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualNormalTransition ActualTriangularPlumbingIsotopy ActualDoublePointPlumbing
open ActualFinitePlumbingRooms ActualDoublePointNormalForm

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap unitDisk}
  (G : CompatiblePlumbingData cap unitDisk P) (i : P.representatives) (δ : ℂ)

theorem native_delta_lt_chart_radius : G.delta < (P.normal_form i).radius := by
  have h := (G.jets.rooms.plumbing i).radius_lt
  rw [G.jets.rooms.same_radius i,G.jets.rooms.same_chart i] at h
  exact lt_of_le_of_lt G.delta_room h

theorem native_left_mem (hδ : NativePushBounds G i δ) : leftBase G i δ∈unitDisk := by
  apply interior_subset
  apply (G.source_interior i).2
  refine ⟨(G.jets.left i).change.B δ,?_,rfl⟩
  simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hδ.left_other.le

theorem native_right_mem (hδ : NativePushBounds G i δ) : rightBase G i δ∈unitDisk := by
  apply interior_subset
  apply (G.source_interior i).1
  refine ⟨(G.jets.right i).change.B δ,?_,rfl⟩
  simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hδ.right_other.le

theorem native_left_model (hδ : NativePushBounds G i δ) :
    leftPush G i δ (leftOffset G i δ) =
      (P.normal_form i).chart.symm (0,(G.jets.left i).change.B δ) := by
  have hu : leftOffset G i δ∈ball (0:ℂ) G.delta := by
    simpa only [mem_ball,dist_eq_norm,sub_zero] using hδ.left_source
  have hw : δ∈ball (0:ℂ) G.rho := by
    simpa only [mem_ball,dist_eq_norm,sub_zero] using hδ.normal
  change G.H (i.val.val.1+leftOffset G i δ,δ)=_
  rw [G.left_matches i _ hu δ hw]
  change (P.normal_form i).chart.symm
    ((G.jets.left i).change.Lambda (leftOffset G i δ,δ))=_
  apply congrArg (P.normal_form i).chart.symm
  rw [(G.jets.left i).change.formula]
  simp only [leftOffset,neg_add_cancel]

theorem native_right_model (hδ : NativePushBounds G i δ) :
    rightPush G i δ (rightOffset G i δ) =
      (P.normal_form i).chart.symm ((G.jets.right i).change.B δ,0) := by
  have hv : rightOffset G i δ∈ball (0:ℂ) G.delta := by
    simpa only [mem_ball,dist_eq_norm,sub_zero] using hδ.right_source
  have hw : δ∈ball (0:ℂ) G.rho := by
    simpa only [mem_ball,dist_eq_norm,sub_zero] using hδ.normal
  change G.H (i.val.val.2+rightOffset G i δ,δ)=_
  rw [G.right_matches i _ hv δ hw]
  change (P.normal_form i).chart.symm
    (((G.jets.right i).change.Lambda (rightOffset G i δ,δ)).2,
      ((G.jets.right i).change.Lambda (rightOffset G i δ,δ)).1)=_
  apply congrArg (P.normal_form i).chart.symm
  rw [(G.jets.right i).change.formula]
  simp only [rightOffset,neg_add_cancel]

theorem native_left_chart_source (hδ : NativePushBounds G i δ) :
    cap (leftBase G i δ)∈(P.normal_form i).chart.source := by
  apply (P.normal_form i).right_mem
  simpa only [mem_ball,dist_eq_norm,sub_zero] using
    lt_trans hδ.left_other (native_delta_lt_chart_radius G i)

theorem native_right_chart_source (hδ : NativePushBounds G i δ) :
    cap (rightBase G i δ)∈(P.normal_form i).chart.source := by
  apply (P.normal_form i).left_mem
  simpa only [mem_ball,dist_eq_norm,sub_zero] using
    lt_trans hδ.right_other (native_delta_lt_chart_radius G i)

theorem native_left_chart (hδ : NativePushBounds G i δ) :
    (P.normal_form i).chart (cap (leftBase G i δ))=(0,(G.jets.left i).change.B δ) := by
  apply (P.normal_form i).right_axis
  simpa only [mem_ball,dist_eq_norm,sub_zero] using
    lt_trans hδ.left_other (native_delta_lt_chart_radius G i)

theorem native_right_chart (hδ : NativePushBounds G i δ) :
    (P.normal_form i).chart (cap (rightBase G i δ))=((G.jets.right i).change.B δ,0) := by
  apply (P.normal_form i).left_axis
  simpa only [mem_ball,dist_eq_norm,sub_zero] using
    lt_trans hδ.right_other (native_delta_lt_chart_radius G i)

theorem native_left_eq (hδ : NativePushBounds G i δ) :
    leftPush G i δ (leftOffset G i δ)=cap (leftBase G i δ) := by
  rw [native_left_model G i δ hδ,←native_left_chart G i δ hδ]
  exact (P.normal_form i).chart.toOpenPartialHomeomorph.left_inv
    (native_left_chart_source G i δ hδ)

theorem native_right_eq (hδ : NativePushBounds G i δ) :
    rightPush G i δ (rightOffset G i δ)=cap (rightBase G i δ) := by
  rw [native_right_model G i δ hδ,←native_right_chart G i δ hδ]
  exact (P.normal_form i).chart.toOpenPartialHomeomorph.left_inv
    (native_right_chart_source G i δ hδ)

end Poincare4D.ActualSameGPushOffNativeSign
#print axioms Poincare4D.ActualSameGPushOffNativeSign.native_left_eq
#print axioms Poincare4D.ActualSameGPushOffNativeSign.native_right_eq
