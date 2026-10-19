import Poincare4D.GlobalPlumbingPushOff

/-! Actual variable normal sections of the global plumbing disk, and a complete
intersection classification. The normal section is an actual continuous map;
only its values at the two double-point preimages enter the crossing terms.
-/
noncomputable section
open Set Metric Topology
open Poincare4D.GlobalSelfPlumbing Poincare4D.GlobalPlumbingCore
open Poincare4D.GlobalPlumbingPushOff

namespace Poincare4D.VariablePlumbingPushOff

def sectionPush (negative : Bool) (σ : C(SourceDisk, NormalDisk)) : C(SourceDisk, Space negative) where
  toFun x := pushOff negative (σ x) x
  continuous_toFun := (continuous_pushOff_joint negative).comp (continuous_id.prodMk σ.continuous)

@[simp] theorem sectionPush_apply (negative : Bool) (σ : C(SourceDisk, NormalDisk)) (x : SourceDisk) :
    sectionPush negative σ x = pushOff negative (σ x) x := rfl

theorem sectionPush_eq_core_of_zero (negative : Bool) (σ : C(SourceDisk, NormalDisk))
    (x : SourceDisk) (hx : (σ x : Plane) = 0) : sectionPush negative σ x = core negative x := by
  have he : σ x = normalZero := Subtype.ext hx
  simp [he]

theorem sectionPush_on_outerPiece (negative : Bool) (σ : C(SourceDisk, NormalDisk)) (x : outerPiece) :
    sectionPush negative σ x.1 = outsideInclusion negative (⟨(x.1 : Plane), x.2⟩, σ x.1) :=
  pushOff_on_outerPiece negative (σ x.1) x

theorem sectionPush_on_holePiece (negative b : Bool) (σ : C(SourceDisk, NormalDisk)) (x : holePiece b) :
    sectionPush negative σ x.1 = localInclusion negative
      (localSheet negative b (holeCoordinate b x) (σ x.1)) :=
  pushOff_on_holePiece negative b (σ x.1) x

theorem sectionPush_outerCircle (negative : Bool) (σ : C(SourceDisk, NormalDisk))
    (z : sphere (0 : Plane) 3) :
    sectionPush negative σ ⟨(z : Plane), mem_closedBall_zero_iff.mpr
      (mem_sphere_zero_iff_norm.mp z.2).le⟩ =
    outerMark negative (z, σ ⟨(z : Plane), mem_closedBall_zero_iff.mpr
      (mem_sphere_zero_iff_norm.mp z.2).le⟩) := pushOff_outerCircle negative _ z

/-- Complete source-pair classification, including the new intersections at
zeros of the variable normal section. The center condition is not a desired
framing assumption; it only fixes the two actual crossing values. -/
theorem sectionPush_eq_core_iff (negative : Bool) (σ : C(SourceDisk, NormalDisk))
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hc : ∀ b, σ (sourceCenter b) = w) (x y : SourceDisk) :
    sectionPush negative σ x = core negative y ↔
      (x = y ∧ (σ x : Plane) = 0) ∨
        ∃ b : Bool, x = sourceCenter b ∧ y = displacedCorePoint negative (!b) w := by
  constructor
  · intro h
    by_cases hx : (σ x : Plane) = 0
    · rw [sectionPush_eq_core_of_zero negative σ x hx] at h
      rcases (core_eq_iff negative x y).mp h with he | ⟨he, _⟩ | ⟨he, _⟩
      · exact Or.inl ⟨he, hx⟩
      · subst x
        rw [hc false] at hx
        exact (hw hx).elim
      · subst x
        rw [hc true] at hx
        exact (hw hx).elim
    · obtain ⟨b, hb, hy⟩ := (pushOff_eq_core_iff negative (σ x) hx x y).mp h
      subst x
      rw [hc b] at hy
      exact Or.inr ⟨b, rfl, hy⟩
  · rintro (⟨rfl, hx⟩ | ⟨b, rfl, rfl⟩)
    · exact sectionPush_eq_core_of_zero negative σ _ hx
    · rw [sectionPush_apply, hc b]
      exact pushOff_center_eq_core negative b w

/-- The entire intersection set is the image of the section zeros together
with the two crossing points; it contains no additional gluing-seam points. -/
theorem intersection_eq_zeros_union_pair (negative : Bool) (σ : C(SourceDisk, NormalDisk))
    (w : NormalDisk) (hw : (w : Plane) ≠ 0) (hc : ∀ b, σ (sourceCenter b) = w) :
    range (sectionPush negative σ) ∩ range (core negative) =
      core negative '' {x | (σ x : Plane) = 0} ∪
        {pushOff negative w (sourceCenter false), pushOff negative w (sourceCenter true)} := by
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    rcases (sectionPush_eq_core_iff negative σ w hw hc x y).mp hy.symm with
      ⟨he, hz⟩ | ⟨b, rfl, _⟩
    · exact Or.inl ⟨x, hz, (sectionPush_eq_core_of_zero negative σ x hz).symm⟩
    · apply Or.inr
      rw [sectionPush_apply, hc b]
      cases b <;> simp
  · rintro (⟨x, hx, rfl⟩ | hp)
    · exact ⟨⟨x, sectionPush_eq_core_of_zero negative σ x hx⟩, ⟨x, rfl⟩⟩
    · rcases mem_insert_iff.mp hp with rfl | hp
      · exact ⟨⟨sourceCenter false, by simp [hc false]⟩,
          ⟨_, (pushOff_center_eq_core negative false w).symm⟩⟩
      · have he := mem_singleton_iff.mp hp
        subst p
        exact ⟨⟨sourceCenter true, by simp [hc true]⟩,
          ⟨_, (pushOff_center_eq_core negative true w).symm⟩⟩

/-- Zeros of such a section never lie at either double-point preimage. -/
theorem zero_ne_center (σ : C(SourceDisk, NormalDisk)) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hc : ∀ b, σ (sourceCenter b) = w) (x : SourceDisk) (hx : (σ x : Plane) = 0) (b : Bool) :
    x ≠ sourceCenter b := by
  rintro rfl
  rw [hc b] at hx
  exact hw hx

/-- The original core is injective when restricted to the actual section's
zero set, because its unique double fiber has nonzero section values. -/
theorem core_injOn_zeros (negative : Bool) (σ : C(SourceDisk, NormalDisk))
    (w : NormalDisk) (hw : (w : Plane) ≠ 0) (hc : ∀ b, σ (sourceCenter b) = w) :
    InjOn (core negative) {x | (σ x : Plane) = 0} := by
  intro x hx y _ h
  rcases (core_eq_iff negative x y).mp h with he | ⟨he, _⟩ | ⟨he, _⟩
  · exact he
  · exact (zero_ne_center σ w hw hc x hx false he).elim
  · exact (zero_ne_center σ w hw hc x hx true he).elim

theorem core_zero_ne_crossing (negative : Bool) (σ : C(SourceDisk, NormalDisk))
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ b x, x ∈ holePiece b → σ x = w)
    (x : SourceDisk) (hx : (σ x : Plane) = 0) (b : Bool) :
    core negative x ≠ pushOff negative w (sourceCenter b) := by
  intro he
  obtain ⟨c, _, hxc⟩ := (pushOff_eq_core_iff negative w hw (sourceCenter b) x).mp he.symm
  subst x
  rw [hh (!c) _ (displacedCorePoint_mem_hole negative (!c) w)] at hx
  exact hw hx

/-- If the actual section is constant and nonzero on both source holes,
its zero-image intersections and the two crossing intersections are disjoint. -/
theorem disjoint_zero_image_crossings (negative : Bool) (σ : C(SourceDisk, NormalDisk))
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ b x, x ∈ holePiece b → σ x = w) :
    Disjoint (core negative '' {x | (σ x : Plane) = 0})
      {pushOff negative w (sourceCenter false), pushOff negative w (sourceCenter true)} := by
  rw [disjoint_left]
  rintro p ⟨x, hx, rfl⟩ hp
  rcases mem_insert_iff.mp hp with he | he
  · exact core_zero_ne_crossing negative σ w hw hh x hx false he
  · exact core_zero_ne_crossing negative σ w hw hh x hx true (mem_singleton_iff.mp he)

end Poincare4D.VariablePlumbingPushOff
