import Poincare4D.FiniteVariablePushOff

/-! Literal bounded plane fields on the finite-kink source disk. Natural
whole-hole values imply the complete image classification and finite count;
zero locations and image separation are derived, not supplied as fields. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteNormalPushOff
open Set Metric Topology Function
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open GlobalPlumbingPushOff (NormalDisk)
open FiniteKinkCore
open FiniteKinkPorts (Label outerRadius)
variable {n : ℕ}

def zeroSet (n : ℕ) (f : Plane → Plane) : Set Plane :=
  {z | z ∈ closedBall (0 : Plane) (outerRadius n) ∧ f z = 0}

def sourceZeros (n : ℕ) (f : Plane → Plane) : Set (SourceDisk n) := {x | f x = 0}

def zeroSource (f : Plane → Plane) (z : zeroSet n f) : SourceDisk n := ⟨z, z.property.1⟩

def zeroImage (sign : Fin n → Bool) (f : Plane → Plane) (z : zeroSet n f) :
    FiniteKinkPlumbing.Space sign := coreDisk sign (zeroSource f z)

def boundedSection (n : ℕ) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius) :
    C(SourceDisk n, NormalDisk) where
  toFun x := ⟨f x, mem_closedBall_zero_iff.mpr (hb x x.property)⟩
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk _

@[simp] theorem boundedSection_apply (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius) (x : SourceDisk n) :
    (boundedSection n f hf hb x : Plane) = f x := rfl

def fieldPush (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius) :
    C(SourceDisk n, FiniteKinkPlumbing.Space sign) := sectionPush sign (boundedSection n f hf hb)

theorem section_on_hole (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (a : Label n) (x : SourceDisk n) (hx : x ∈ holePiece a) : boundedSection n f hf hb x = w :=
  Subtype.ext (hh a x hx)

theorem zeroSource_ne_center (f : Plane → Plane) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (z : zeroSet n f) (a : Label n) : zeroSource f z ≠ sourceCenter a := by
  intro h
  have he : (z : Plane) = FiniteKinkPorts.center a := congrArg Subtype.val h
  have hc := hh a z (by rw [he]; norm_num [portRadius])
  exact hw (hc.symm.trans z.property.2)

theorem zeroImage_injective (sign : Fin n → Bool) (f : Plane → Plane) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane)) :
    Injective (zeroImage sign f) := by
  intro z v h
  rcases (core_eq_iff sign (zeroSource f z) (zeroSource f v)).mp h with he | ⟨k, b, he, _⟩
  · apply Subtype.ext
    exact congrArg (fun x : SourceDisk n => (x : Plane)) he
  · exact (zeroSource_ne_center f w hw hh z (k, b) he).elim

theorem zeroImage_ne_crossing (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (z : zeroSet n f) (a : Label n) : zeroImage sign f z ≠ crossing sign w a :=
  core_zero_ne_crossing sign (boundedSection n f hf hb) w hw
    (section_on_hole f hf hb w hh) (zeroSource f z) z.property.2 a

theorem range_zeroImage (sign : Fin n → Bool) (f : Plane → Plane) :
    range (zeroImage sign f) = coreDisk sign '' sourceZeros n f := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨zeroSource f z, z.property.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, x.property, hx⟩, rfl⟩

theorem fieldPush_eq_core_iff (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (x y : SourceDisk n) : fieldPush sign f hf hb x = coreDisk sign y ↔
      (x = y ∧ f x = 0) ∨
        ∃ a : Label n, x = sourceCenter a ∧ y = displacedCorePoint sign (a.1, !a.2) w :=
  sectionPush_eq_core_iff sign (boundedSection n f hf hb) w hw
    (fun a => section_on_hole f hf hb w hh a _ (sourceCenter_mem_hole a)) x y

theorem intersection_eq_zeroImage_union_crossings (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane)) :
    range (fieldPush sign f hf hb) ∩ range (coreDisk sign) =
      range (zeroImage sign f) ∪ range (crossing sign w) := by
  rw [fieldPush, intersection_eq_zeros_union_crossings sign (boundedSection n f hf hb) w hw
    (fun a => section_on_hole f hf hb w hh a _ (sourceCenter_mem_hole a)), range_zeroImage]
  rfl

theorem disjoint_zeroImage_crossings (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane)) :
    Disjoint (range (zeroImage sign f)) (range (crossing sign w)) := by
  rw [disjoint_left]
  rintro p ⟨z, rfl⟩ ⟨a, ha⟩
  exact zeroImage_ne_crossing sign f hf hb w hw hh z a ha.symm

theorem zero_norm_lt (f : Plane → Plane)
    (hboundary : ∀ z, ‖z‖ = outerRadius n → f z ≠ 0) (z : zeroSet n f) :
    ‖(z : Plane)‖ < outerRadius n := by
  have hn := mem_closedBall_zero_iff.mp z.property.1
  apply lt_of_le_of_ne hn
  intro he
  exact hboundary z he z.property.2

theorem zero_far_holes (f : Plane → Plane) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (z : zeroSet n f) (a : Label n) : portRadius < dist (z : Plane) (FiniteKinkPorts.center a) := by
  by_contra h
  exact hw ((hh a z (le_of_not_gt h)).symm.trans z.property.2)

theorem zero_mem_outsideBase (f : Plane → Plane) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (z : zeroSet n f) : (z : Plane) ∈ FiniteKinkPorts.outsideBase n := by
  refine ⟨z.property.1, ?_⟩
  rintro h
  obtain ⟨a, ha⟩ := mem_iUnion.mp h
  exact not_lt_of_ge (zero_far_holes f w hw hh z a).le (mem_ball.mp ha)

theorem finite_field_intersections (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (hz : (zeroSet n f).Finite) :
    (range (fieldPush sign f hf hb) ∩ range (coreDisk sign)).Finite := by
  rw [intersection_eq_zeroImage_union_crossings sign f hf hb w hw hh]
  let : Fintype (zeroSet n f) := hz.fintype
  exact (finite_range _).union (finite_range _)

theorem ncard_field_intersections (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (hz : (zeroSet n f).Finite) :
    (range (fieldPush sign f hf hb) ∩ range (coreDisk sign)).ncard = (zeroSet n f).ncard + 2 * n := by
  rw [intersection_eq_zeroImage_union_crossings sign f hf hb w hw hh]
  let : Fintype (zeroSet n f) := hz.fintype
  rw [ncard_union_eq (disjoint_zeroImage_crossings sign f hf hb w hw hh)
    (finite_range _) (finite_range _), ncard_range_of_injective (zeroImage_injective sign f w hw hh),
    crossings_ncard sign w hw]
  rfl

end Poincare4D.FiniteNormalPushOff
