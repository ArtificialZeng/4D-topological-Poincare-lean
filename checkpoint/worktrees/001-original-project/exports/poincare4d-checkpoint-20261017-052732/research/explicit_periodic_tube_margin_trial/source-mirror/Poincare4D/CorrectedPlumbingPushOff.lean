import Poincare4D.VariablePlumbingPushOff
import Poincare4D.SectionZeros
import Mathlib.Data.Set.Card

/-! The actual corrected global push-off obtained by composing the constructed
bounded normal section with the joint plumbing push-off. Its four geometric
intersection points are classified and proved distinct. -/
noncomputable section
open Set Metric Topology
open Poincare4D.GlobalSelfPlumbing Poincare4D.GlobalPlumbingCore
open Poincare4D.GlobalPlumbingPushOff Poincare4D.VariablePlumbingPushOff
open Poincare4D.NormalSectionConstruction Poincare4D.NormalSectionZeros

namespace Poincare4D.CorrectedPlumbingPushOff

def correctedPush (negative : Bool) (w : NormalDisk) : C(SourceDisk, Space negative) :=
  sectionPush negative (normalSection negative w)

theorem section_constant_on_hole (negative : Bool) (w : NormalDisk) (b : Bool)
    (x : SourceDisk) (hx : x ∈ holePiece b) : normalSection negative w x = w :=
  normalSection_hole_constant negative b w x (hx.trans (by norm_num : portRadius ≤ 3 / 8))

theorem section_center (negative : Bool) (w : NormalDisk) (b : Bool) :
    normalSection negative w (sourceCenter b) = w :=
  section_constant_on_hole negative w b _ (sourceCenter_mem_hole b)

theorem correctedPush_eq_core_iff (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (x y : SourceDisk) : correctedPush negative w x = core negative y ↔
      (x = y ∧ (x = zeroSource false ∨ x = zeroSource true)) ∨
        ∃ b : Bool, x = sourceCenter b ∧ y = displacedCorePoint negative (!b) w := by
  rw [correctedPush, sectionPush_eq_core_iff negative _ w hw (section_center negative w),
    normalSection_eq_zero_iff negative w hw]

theorem zero_set (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    {x : SourceDisk | (normalSection negative w x : Plane) = 0} =
      {zeroSource false, zeroSource true} := by
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  exact normalSection_eq_zero_iff negative w hw x

theorem intersection_eq_four (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    range (correctedPush negative w) ∩ range (core negative) =
      {core negative (zeroSource false), core negative (zeroSource true)} ∪
        {pushOff negative w (sourceCenter false), pushOff negative w (sourceCenter true)} := by
  rw [correctedPush, intersection_eq_zeros_union_pair negative _ w hw (section_center negative w),
    zero_set negative w hw]
  simp only [image_pair]

theorem zero_core_injective (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    Function.Injective (fun b : Bool => core negative (zeroSource b)) := by
  intro b c he
  have hz (b : Bool) : (normalSection negative w (zeroSource b) : Plane) = 0 := by
    apply (normalSection_eq_zero_iff negative w hw _).mpr
    cases b <;> simp
  have hs := core_injOn_zeros negative (normalSection negative w) w hw
    (section_center negative w) (hz b) (hz c) he
  exact zeroPoint_injective (congrArg Subtype.val hs)

theorem crossing_injective (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    Function.Injective (fun b : Bool => pushOff negative w (sourceCenter b)) := by
  intro b c h
  cases b <;> cases c
  · rfl
  · exact (pushOff_centers_ne negative w hw h).elim
  · exact (pushOff_centers_ne negative w hw h.symm).elim
  · rfl

theorem disjoint_zero_crossing_pairs (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    Disjoint ({core negative (zeroSource false), core negative (zeroSource true)} : Set (Space negative))
      {pushOff negative w (sourceCenter false), pushOff negative w (sourceCenter true)} := by
  have h := disjoint_zero_image_crossings negative (normalSection negative w) w hw
    (section_constant_on_hole negative w)
  rw [zero_set negative w hw] at h
  simpa only [image_pair] using h

/-- An explicit four-point parametrization of the entire intersection set. -/
def intersectionPoint (negative : Bool) (w : NormalDisk) (p : Bool × Bool) : Space negative :=
  if p.1 then pushOff negative w (sourceCenter p.2) else core negative (zeroSource p.2)

theorem injective_intersectionPoint (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    Function.Injective (intersectionPoint negative w) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have hz (b : Bool) : core negative (zeroSource b) ∈
      ({core negative (zeroSource false), core negative (zeroSource true)} : Set (Space negative)) := by
    cases b <;> simp
  have hc (b : Bool) : pushOff negative w (sourceCenter b) ∈
      ({pushOff negative w (sourceCenter false), pushOff negative w (sourceCenter true)} : Set (Space negative)) := by
    cases b <;> simp
  cases a <;> cases c
  · change core negative (zeroSource b) = core negative (zeroSource d) at h
    have hb : b = d := zero_core_injective negative w hw h
    subst d
    rfl
  · change core negative (zeroSource b) = pushOff negative w (sourceCenter d) at h
    exact (disjoint_left.mp (disjoint_zero_crossing_pairs negative w hw) (hz b)
      (h.symm ▸ hc d)).elim
  · change pushOff negative w (sourceCenter b) = core negative (zeroSource d) at h
    exact (disjoint_left.mp (disjoint_zero_crossing_pairs negative w hw) (hz d)
      (h ▸ hc b)).elim
  · change pushOff negative w (sourceCenter b) = pushOff negative w (sourceCenter d) at h
    have hb : b = d := crossing_injective negative w hw h
    subst d
    rfl

theorem range_intersectionPoint (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    range (intersectionPoint negative w) = range (correctedPush negative w) ∩ range (core negative) := by
  rw [intersection_eq_four negative w hw]
  ext p
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    cases a <;> cases b <;> simp [intersectionPoint]
  · rintro (hp | hp)
    · rcases mem_insert_iff.mp hp with h | h
      · exact ⟨(false, false), h.symm⟩
      · exact ⟨(false, true), (mem_singleton_iff.mp h).symm⟩
    · rcases mem_insert_iff.mp hp with h | h
      · exact ⟨(true, false), h.symm⟩
      · exact ⟨(true, true), (mem_singleton_iff.mp h).symm⟩

theorem intersection_ncard (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    (range (correctedPush negative w) ∩ range (core negative)).ncard = 4 := by
  rw [← range_intersectionPoint negative w hw,
    ncard_range_of_injective (injective_intersectionPoint negative w hw)]
  simp

end Poincare4D.CorrectedPlumbingPushOff
