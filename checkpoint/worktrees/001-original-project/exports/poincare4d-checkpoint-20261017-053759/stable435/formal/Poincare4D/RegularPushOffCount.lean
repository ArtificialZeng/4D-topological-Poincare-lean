import Poincare4D.GeneralZeroGerms
import Poincare4D.NormalFrameIndex
import Poincare4D.CorrectedPlumbingPushOff
import Poincare4D.GlobalPushOffCoordinates
import Mathlib.Algebra.BigOperators.Finprod

/-! Sum the derivative signs over the actual image intersection, with a
unique parameter for every geometric point. The two crossing contributions
are retained separately from the finite normal-zero index sum. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.RegularPushOffCount
open Set Metric Topology
open GlobalSelfPlumbing GlobalPlumbingCore GlobalPlumbingPushOff
open RegularNormalPushOff PlumbingFrameTransport
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

abbrev Index (f : Plane → Plane) := Sum (zeroSet f) Bool

def point (negative : Bool) (f : Plane → Plane) (w : NormalDisk) : Index f → Space negative
  | Sum.inl z => zeroImage negative f z
  | Sum.inr b => pushOff negative w (sourceCenter b)

theorem point_injective (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane)) :
    Function.Injective (point negative f w) := by
  intro p q h
  cases p with
  | inl z =>
    cases q with
    | inl v => exact congrArg Sum.inl (zeroImage_injective negative f w hw hh h)
    | inr b => exact (zeroImage_ne_crossing negative f hf hb w hw hh z b h).elim
  | inr b =>
    cases q with
    | inl z => exact (zeroImage_ne_crossing negative f hf hb w hw hh z b h.symm).elim
    | inr c => exact congrArg Sum.inr (CorrectedPlumbingPushOff.crossing_injective negative w hw h)

theorem range_point (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane)) :
    range (point negative f w) = range (push negative f hf hb) ∩ range (core negative) := by
  rw [intersection_eq_zeroImage_union_pair negative f hf hb w hw hh]
  ext q
  constructor
  · rintro ⟨z | b, rfl⟩
    · exact Or.inl ⟨z, rfl⟩
    · apply Or.inr
      cases b <;> simp [point]
  · rintro (⟨z, rfl⟩ | h)
    · exact ⟨Sum.inl z, rfl⟩
    · rcases mem_insert_iff.mp h with h | h
      · exact ⟨Sum.inr false, h.symm⟩
      · exact ⟨Sum.inr true, (mem_singleton_iff.mp h).symm⟩

def pointFrame (negative : Bool) (f : Plane → Plane) (w : NormalDisk) :
    Index f → Ambient →L[ℝ] Ambient
  | Sum.inl z => NormalSectionLocalIndices.graphFrame (fderiv ℝ f z)
  | Sum.inr b => GlobalPushOffCoordinates.intersectionFrame negative b w

/-- The zero contribution uses the ordered derivatives of the genuine local
graph and core expressions, as read in `exists_zero_outside_germs`. -/
theorem pointFrame_zero_eq_actual (negative : Bool) (f : Plane → Plane) (w : NormalDisk)
    (z : zeroSet f) (hd : DifferentiableAt ℝ f (z : Plane)) :
    pointFrame negative f w (Sum.inl z) = outsideDerivativeFrame f z := by
  exact (outsideDerivativeFrame_eq f z hd).symm

/-- On the whole hole chart the general section has the same affine expression
as the constant section; `push_hole_sourceChart` supplies that geometric equality. -/
theorem pointFrame_crossing_eq_actual (negative : Bool) (f : Plane → Plane) (w : NormalDisk)
    (b : Bool) :
    pointFrame negative f w (Sum.inr b) =
      GlobalPushOffCoordinates.intersectionFrame negative b w := rfl

theorem pointFrame_bijective (negative : Bool) (f : Plane → Plane) (w : NormalDisk)
    (hd : ∀ z ∈ zeroSet f, DifferentiableAt ℝ f z)
    (hr : ∀ z ∈ zeroSet f, (fderiv ℝ f z).toLinearMap.det ≠ 0) (p : Index f) :
    Function.Bijective (pointFrame negative f w p) := by
  cases p with
  | inl z =>
    rw [pointFrame_zero_eq_actual negative f w z (hd z z.property)]
    exact bijective_outsideDerivativeFrame f z (hd z z.property) (hr z z.property)
  | inr b => exact GlobalPushOffCoordinates.bijective_intersectionFrame negative b w

def pointSign (negative : Bool) (f : Plane → Plane) (w : NormalDisk)
    (p : Space negative) : ℤ :=
  frameSign (pointFrame negative f w (Function.invFun (point negative f w) p))

/-- Only the actual point range is summed, so repeated parametrizations could
not create multiple copies of a geometric intersection. -/
def signedCount (negative : Bool) (f : Plane → Plane) (w : NormalDisk) : ℤ :=
  ∑ᶠ p : range (point negative f w), pointSign negative f w p

theorem signedCount_eq_actual_intersection_sum (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane)) :
    signedCount negative f w =
      ∑ᶠ p : ↥(range (push negative f hf hb) ∩ range (core negative)), pointSign negative f w p := by
  unfold signedCount
  rw [range_point negative f hf hb w hw hh]

theorem pointSign_point (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (p : Index f) :
    pointSign negative f w (point negative f w p) = frameSign (pointFrame negative f w p) := by
  rw [pointSign, Function.leftInverse_invFun (point_injective negative f hf hb w hw hh) p]

theorem signedCount_eq_parameter_sum (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane)) :
    signedCount negative f w = ∑ᶠ p : Index f, frameSign (pointFrame negative f w p) := by
  let e := Equiv.ofInjective (point negative f w) (point_injective negative f hf hb w hw hh)
  rw [signedCount, ← finsum_comp_equiv e]
  apply finsum_congr
  intro p
  exact pointSign_point negative f hf hb w hw hh p

/-- Equality with the real normal-derivative index sum plus the two genuine
crossing contributions. Finiteness is needed to avoid the infinite-sum junk value. -/
theorem signedCount_eq_normal_sum (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (hfinite : (zeroSet f).Finite) :
    signedCount negative f w =
      (∑ᶠ z : zeroSet f, (SignType.sign (fderiv ℝ f z).toLinearMap.det : ℤ)) +
        (if negative then -2 else 2) := by
  classical
  let := hfinite.fintype
  rw [signedCount_eq_parameter_sum negative f hf hb w hw hh,
    finsum_eq_sum_of_fintype, Fintype.sum_sum_type, finsum_eq_sum_of_fintype]
  simp only [pointFrame, NormalFrameIndex.graphFrame_sign]
  congr 1
  simp only [frameSign, GlobalPushOffCoordinates.det_intersectionFrame]
  cases negative <;> norm_num [Fintype.sum_bool]

end Poincare4D.RegularPushOffCount
