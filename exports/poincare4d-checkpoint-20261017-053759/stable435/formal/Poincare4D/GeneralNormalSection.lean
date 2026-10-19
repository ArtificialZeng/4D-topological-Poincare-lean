import Poincare4D.VariablePlumbingPushOff
import Mathlib.Data.Set.Card

/-! Actual bounded sections associated to general source-disk normal fields.
The hole and boundary hypotheses refer to literal field values.  No zero
position, chart recognition, intersection or framing conclusion is an input. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.RegularNormalPushOff
open Set Metric Topology
open GlobalSelfPlumbing GlobalPlumbingCore GlobalPlumbingPushOff

def zeroSet (f : Plane → Plane) : Set Plane := {z | z ∈ closedBall (0 : Plane) 3 ∧ f z = 0}
def sourceZeros (f : Plane → Plane) : Set SourceDisk := {x | f (x : Plane) = 0}

def zeroSource (f : Plane → Plane) (z : zeroSet f) : SourceDisk := ⟨z, z.property.1⟩
def zeroImage (negative : Bool) (f : Plane → Plane) (z : zeroSet f) : Space negative :=
  core negative (zeroSource f z)

def boundedSection (f : Plane → Plane) (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) : C(SourceDisk, NormalDisk) where
  toFun x := ⟨f x, mem_closedBall_zero_iff.mpr (hb x x.property)⟩
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk _

@[simp] theorem section_apply (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (x : SourceDisk) :
    (boundedSection f hf hb x : Plane) = f x := rfl

def push (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) : C(SourceDisk, Space negative) :=
  VariablePlumbingPushOff.sectionPush negative (boundedSection f hf hb)

theorem section_on_hole (f : Plane → Plane) (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (b : Bool) (x : SourceDisk) (hx : x ∈ holePiece b) : boundedSection f hf hb x = w :=
  Subtype.ext (hh b x hx)

theorem section_center (f : Plane → Plane) (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (b : Bool) : boundedSection f hf hb (sourceCenter b) = w :=
  section_on_hole f hf hb w hh b _ (sourceCenter_mem_hole b)

theorem zeroSource_ne_center (f : Plane → Plane) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (z : zeroSet f) (b : Bool) : zeroSource f z ≠ sourceCenter b := by
  intro h
  have he : (z : Plane) = GlobalSelfPlumbing.center b := congrArg Subtype.val h
  have hc := hh b z (by rw [he]; norm_num [portRadius])
  exact hw (hc.symm.trans z.property.2)

theorem zeroImage_injective (negative : Bool) (f : Plane → Plane) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane)) :
    Function.Injective (zeroImage negative f) := by
  intro z v h
  rcases (core_eq_iff negative (zeroSource f z) (zeroSource f v)).mp h with h | ⟨h, _⟩ | ⟨h, _⟩
  · apply Subtype.ext
    exact congrArg (fun x : SourceDisk => (x : Plane)) h
  · exact (zeroSource_ne_center f w hw hh z false h).elim
  · exact (zeroSource_ne_center f w hw hh z true h).elim

theorem zeroImage_ne_crossing (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (z : zeroSet f) (b : Bool) : zeroImage negative f z ≠ pushOff negative w (sourceCenter b) :=
  VariablePlumbingPushOff.core_zero_ne_crossing negative (boundedSection f hf hb) w hw
    (section_on_hole f hf hb w hh) (zeroSource f z) z.property.2 b

theorem range_zeroImage (negative : Bool) (f : Plane → Plane) :
    range (zeroImage negative f) = core negative '' sourceZeros f := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨zeroSource f z, z.property.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, x.property, hx⟩, rfl⟩

theorem intersection_eq_zeroImage_union_pair (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane)) :
    range (push negative f hf hb) ∩ range (core negative) = range (zeroImage negative f) ∪
      {pushOff negative w (sourceCenter false), pushOff negative w (sourceCenter true)} := by
  rw [push, VariablePlumbingPushOff.intersection_eq_zeros_union_pair negative (boundedSection f hf hb)
    w hw (section_center f hf hb w hh), range_zeroImage]
  rfl

theorem zero_norm_lt (f : Plane → Plane)
    (hboundary : ∀ z, ‖z‖ = 3 → f z ≠ 0) (z : zeroSet f) : ‖(z : Plane)‖ < 3 := by
  have hn := mem_closedBall_zero_iff.mp z.property.1
  apply lt_of_le_of_ne hn
  intro he
  exact hboundary z he z.property.2

theorem zero_far_holes (f : Plane → Plane) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (z : zeroSet f) (b : Bool) : portRadius < dist (z : Plane) (GlobalSelfPlumbing.center b) := by
  by_contra h
  exact hw ((hh b z (le_of_not_gt h)).symm.trans z.property.2)

theorem zero_mem_outsideBase (f : Plane → Plane) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (z : zeroSet f) : (z : Plane) ∈ outsideBase := by
  refine ⟨z.property.1, ?_⟩
  rintro (h | h)
  · exact (not_lt_of_ge (zero_far_holes f w hw hh z false).le)
      (by simpa [GlobalSelfPlumbing.center] using mem_ball.mp h)
  · exact (not_lt_of_ge (zero_far_holes f w hw hh z true).le)
      (by simpa [GlobalSelfPlumbing.center] using mem_ball.mp h)

theorem push_eq_core_iff (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (x y : SourceDisk) : push negative f hf hb x = core negative y ↔
      (x = y ∧ f x = 0) ∨ ∃ b, x = sourceCenter b ∧ y = displacedCorePoint negative (!b) w :=
  VariablePlumbingPushOff.sectionPush_eq_core_iff negative (boundedSection f hf hb) w hw
    (section_center f hf hb w hh) x y

theorem disjoint_zeroImage_crossings (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane)) :
    Disjoint (range (zeroImage negative f))
      {pushOff negative w (sourceCenter false), pushOff negative w (sourceCenter true)} := by
  rw [disjoint_left]
  rintro p ⟨z, rfl⟩ hp
  rcases mem_insert_iff.mp hp with hp | hp
  · exact zeroImage_ne_crossing negative f hf hb w hw hh z false hp
  · exact zeroImage_ne_crossing negative f hf hb w hw hh z true (mem_singleton_iff.mp hp)

theorem finite_intersections (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (hz : (zeroSet f).Finite) : (range (push negative f hf hb) ∩ range (core negative)).Finite := by
  rw [intersection_eq_zeroImage_union_pair negative f hf hb w hw hh]
  let : Fintype (zeroSet f) := hz.fintype
  exact (finite_range _).union (toFinite _)

theorem ncard_intersections (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (hz : (zeroSet f).Finite) :
    (range (push negative f hf hb) ∩ range (core negative)).ncard = (zeroSet f).ncard + 2 := by
  rw [intersection_eq_zeroImage_union_pair negative f hf hb w hw hh]
  let : Fintype (zeroSet f) := hz.fintype
  rw [ncard_union_eq (disjoint_zeroImage_crossings negative f hf hb w hw hh)
    (finite_range _) (toFinite _), ncard_range_of_injective (zeroImage_injective negative f w hw hh),
    ncard_pair (pushOff_centers_ne negative w hw)]
  rfl

end Poincare4D.RegularNormalPushOff
