import ActualWholeCalibratedHalfhandleLaws
import ActualCompactMiddleAvoidance

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualWholeRetainedHalfhandle
open ActualWholeCalibratedHalfhandle ActualCompactEndCollar RegularEmbeddedArcTube
  ActualHeightCompensatedFoot RetainedClosedComponents RetainedCollarHalfspace

/-- Only the inward label is rescaled; every original tube label is unchanged. -/
def wholeNormalScale {r : ℝ} (τ : unitInterval) :
    WholeHalfHandleDomain r → WholeHalfHandleDomain r :=
  fun q => (q.1,scaledTime τ q.2)

@[fun_prop] theorem wholeNormalScale_continuous {r : ℝ} (τ : unitInterval) :
    Continuous (wholeNormalScale (r:=r) τ) := by
  unfold wholeNormalScale scaledTime
  fun_prop

theorem wholeNormalScale_closedEmbedding {r : ℝ} (τ : unitInterval)
    (hτ : 0 < (τ:ℝ)) : IsClosedEmbedding (wholeNormalScale (r:=r) τ) := by
  apply (wholeNormalScale_continuous τ).isClosedEmbedding
  intro q q' heq
  apply Prod.ext
  · have ht := congrArg (fun z : WholeHalfHandleDomain r => z.1) heq
    exact ht
  · apply Subtype.ext
    have hs := congrArg (fun z : WholeHalfHandleDomain r => (z.2:ℝ)) heq
    exact mul_left_cancel₀ hτ.ne' hs

@[simp] theorem wholeNormalScale_zero {r : ℝ} (τ : unitInterval)
    (z : ClosedArcTubeDomain r) : wholeNormalScale τ (z,0) = (z,0) := by
  unfold wholeNormalScale
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [scaledTime]

/-- The entire actual level foot belongs to the anchor's retained raw component.
The proof uses its true preconnected disk-times-interval image. -/
theorem whole_level_foot_mem_retained
    {X : Type*} [TopologicalSpace X] {r : ℝ} (hr : 0 ≤ r)
    (E : WholeHalfHandleDomain r → X) (hE : Continuous E)
    (g : X → ℝ) (a : ℝ) (c : unitInterval)
    (hheight : ∀ (v : Metric.closedBall (0:FootNormal) r) (s : unitInterval),
      g (E ((c,v),s)) = a)
    (hanchor : E ((c,⟨0,Metric.mem_closedBall_self hr⟩),0) ∈ retained {x | a ≤ g x}) :
    ∀ (v : Metric.closedBall (0:FootNormal) r) (s : unitInterval),
      E ((c,v),s) ∈ retained {x | a ≤ g x} := by
  have : PreconnectedSpace (Metric.closedBall (0:FootNormal) r) :=
    Subtype.preconnectedSpace (convex_closedBall (0:FootNormal) r).isPreconnected
  let J := Metric.closedBall (0:FootNormal) r × unitInterval
  let face : J → X := fun z => E ((c,z.1),z.2)
  have hface : Continuous face := by
    unfold face
    exact hE.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have ha : face (⟨0,Metric.mem_closedBall_self hr⟩,0) ∈ retained {x | a ≤ g x} := hanchor
  have hraw : ∀ z ∈ (univ:Set J), a ≤ g (face z) := by
    intro z _
    exact (hheight z.1 z.2).ge
  have hall := image_preconnected_mem_retained (K:=(univ:Set J)) isPreconnected_univ
    hface.continuousOn (mem_univ _) ha hraw
  intro v s
  exact hall (v,s) (mem_univ _)

end Poincare4D.ActualWholeRetainedHalfhandle
