import Poincare4D.CorrectedOutsideGerms
import Poincare4D.CorrectedCrossingGerms
import Poincare4D.PlumbingFrameTransport
import Poincare4D.CorrectedBoundaryTwist

/-! Finite signed count of the four exhaustively classified actual intersections.
Signs are computed from actual derivatives, rather than assigned to the points.
The boundary comparison is for this concrete constructed perturbation only. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.CorrectedSignedCount
open Set Metric Topology
open GlobalSelfPlumbing GlobalPlumbingCore GlobalPlumbingPushOff
open CorrectedPlumbingPushOff CorrectedPushOffGerms PlumbingFrameTransport
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def pointFrame (negative : Bool) (w : NormalDisk) (p : Bool × Bool) : Ambient →L[ℝ] Ambient :=
  if p.1 then crossingFrame negative p.2 w else outsideFrame negative p.2 w

theorem pointFrame_bijective (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (p : Bool × Bool) : Function.Bijective (pointFrame negative w p) := by
  rcases p with ⟨a, b⟩
  cases a
  · exact bijective_outsideFrame negative b w hw
  · exact bijective_crossingFrame negative b w

theorem outside_sign (negative b : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    frameSign (outsideFrame negative b w) = if negative then 1 else -1 := by
  have hp := NormalSectionLocalIndices.determinant_magnitude_positive (w : Plane) hw
  simp only [frameSign, det_outsideFrame]
  cases negative <;> simp [hp, not_lt_of_ge hp.le]

theorem crossing_sign (negative b : Bool) (w : NormalDisk) :
    frameSign (crossingFrame negative b w) = if negative then -1 else 1 := by
  simp only [frameSign, det_crossingFrame]
  cases negative <;> norm_num

theorem pointFrame_sign (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (p : Bool × Bool) :
    frameSign (pointFrame negative w p) =
      if p.1 then (if negative then -1 else 1) else (if negative then 1 else -1) := by
  rcases p with ⟨a, b⟩
  cases a
  · exact outside_sign negative b w hw
  · exact crossing_sign negative b w

theorem sum_parameter_signs (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    ∑ p : Bool × Bool, frameSign (pointFrame negative w p) = 0 := by
  simp only [pointFrame_sign negative w hw]
  cases negative <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

/-- The derivative frame sign is unchanged by the linear part of every
proved physical chart transition. The actual overlap and chain-rule bridge
is `PlumbingFrameTransport.actual_overlap_frames`. -/
theorem pointFrame_sign_after_transition (negative : Bool) (w : NormalDisk) (p : Bool × Bool)
    (i j : GlobalPlumbingInteriorAtlas.ChartIndex) :
    frameSign ((PlumbingOrientationTransitions.transitionLinear negative i j).toContinuousLinearMap.comp
      (pointFrame negative w p)) = frameSign (pointFrame negative w p) := by
  have hd : ((PlumbingOrientationTransitions.transitionLinear negative i j).toContinuousLinearMap.comp
      (pointFrame negative w p)).toLinearMap.det = (pointFrame negative w p).toLinearMap.det := by
    change LinearMap.det ((PlumbingOrientationTransitions.transitionLinear negative i j).toLinearMap.comp
      (pointFrame negative w p).toLinearMap) = _
    rw [LinearMap.det_comp, PlumbingOrientationTransitions.det_transitionLinear, one_mul]
  simp only [frameSign, hd]

theorem sum_signs_after_transitions (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (i j : Bool × Bool → GlobalPlumbingInteriorAtlas.ChartIndex) :
    ∑ p : Bool × Bool,
      frameSign ((PlumbingOrientationTransitions.transitionLinear negative (i p) (j p)).toContinuousLinearMap.comp
        (pointFrame negative w p)) = 0 := by
  simp only [pointFrame_sign_after_transition]
  exact sum_parameter_signs negative w hw

/-- Finite set of the actual quotient-space intersection points. -/
def intersectionPoints (negative : Bool) (w : NormalDisk) : Finset (Space negative) := by
  classical
  exact Finset.univ.image (intersectionPoint negative w)

theorem mem_intersectionPoints (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (p : Space negative) :
    p ∈ intersectionPoints negative w ↔ p ∈ range (correctedPush negative w) ∩ range (core negative) := by
  classical
  rw [← range_intersectionPoint negative w hw]
  simp [intersectionPoints]

/-- The coordinate derivative sign attached to a point of the actual finite intersection.
Only values on `intersectionPoints` are used; injectivity makes their parameters unique. -/
def pointSign (negative : Bool) (w : NormalDisk) (p : Space negative) : ℤ :=
  frameSign (pointFrame negative w (Function.invFun (intersectionPoint negative w) p))

theorem pointSign_intersectionPoint (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (p : Bool × Bool) :
    pointSign negative w (intersectionPoint negative w p) = frameSign (pointFrame negative w p) := by
  rw [pointSign, Function.leftInverse_invFun (injective_intersectionPoint negative w hw) p]

/-- Sum over all actual image intersection points, each counted exactly once. -/
def signedCount (negative : Bool) (w : NormalDisk) : ℤ :=
  ∑ p ∈ intersectionPoints negative w, pointSign negative w p

theorem signedCount_zero (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    signedCount negative w = 0 := by
  classical
  unfold signedCount intersectionPoints
  rw [Finset.sum_image (by
    intro a _ b _ h
    exact injective_intersectionPoint negative w hw h)]
  simp only [pointSign_intersectionPoint negative w hw]
  exact sum_parameter_signs negative w hw

theorem correctedPush_boundary_twist (negative : Bool) (w : NormalDisk)
    (z : CorrectedBoundaryTwist.OuterCircle) :
    correctedPush negative w (CorrectedBoundaryTwist.outerSource z) =
      outerMark negative (CorrectedBoundaryTwist.markingTwist negative (z, w)) :=
  CorrectedBoundaryTwist.sectionPush_outerCircle_twist negative w z

/-- All four actual intersection points, nondegenerate derivative frames,
zero signed sum and the exact whole boundary of this single constructed map. -/
theorem four_intersections_with_zero_count_and_boundary (negative : Bool) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0) :
    (range (correctedPush negative w) ∩ range (core negative)).ncard = 4 ∧
    (∀ p : Bool × Bool, Function.Bijective (pointFrame negative w p)) ∧
    signedCount negative w = 0 ∧
    (∀ z : CorrectedBoundaryTwist.OuterCircle,
      correctedPush negative w (CorrectedBoundaryTwist.outerSource z) =
        outerMark negative (CorrectedBoundaryTwist.markingTwist negative (z, w))) :=
  ⟨intersection_ncard negative w hw, pointFrame_bijective negative w hw,
    signedCount_zero negative w hw, correctedPush_boundary_twist negative w⟩

/-- The two actual constant-normal crossing frames, with the same ordering. -/
def rawSignedCount (negative : Bool) (w : NormalDisk) : ℤ :=
  ∑ b : Bool, frameSign (GlobalPushOffCoordinates.intersectionFrame negative b w)

theorem rawSignedCount_eq (negative : Bool) (w : NormalDisk) :
    rawSignedCount negative w = if negative then -2 else 2 := by
  simp only [rawSignedCount, frameSign, GlobalPushOffCoordinates.det_intersectionFrame]
  cases negative <;> norm_num [Fintype.sum_bool]

/-- For the constructed perturbation, its change of signed count equals the
winding of its actual boundary normal loop. This is not an invariance theorem
for arbitrary perturbations with the same boundary. -/
theorem count_change_eq_boundary_winding (negative : Bool) (a : ℝ) (ha : 0 < a)
    (har : a ≤ normalRadius) :
    let w := FramingInvariant.positivePoint normalRadius a ha har
    signedCount negative w.val - rawSignedCount negative w.val =
      FramingInvariant.normalWinding (CorrectedBoundaryTwist.boundaryNormalLoop negative w) := by
  dsimp only
  rw [signedCount_zero negative _ (FramingInvariant.positivePoint normalRadius a ha har).property,
    rawSignedCount_eq, CorrectedBoundaryTwist.normalWinding_boundaryNormalLoop]
  cases negative <;> norm_num [CorrectedBoundaryTwist.exponent]

end Poincare4D.CorrectedSignedCount
