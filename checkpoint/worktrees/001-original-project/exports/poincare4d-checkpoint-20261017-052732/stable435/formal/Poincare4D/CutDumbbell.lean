import Poincare4D.CutParentBall
import DifferentialGeometry.Topology.Attachment.AdjunctionHomeomorph

/-! The actual union of the two complete co-cores and the entire joining
cut tube is their precise adjunction along its two endpoint disks. This
does not yet assert that this union is a ball or locally flat. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutDumbbell
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology ActualParentKirbyBridge CutParentBall

abbrev Feet := Bool × Cocore
abbrev Ends (negative : Bool) := Bool × CutGeneratorLift.NormalDisk negative
abbrev Cylinder (negative : Bool) := I × CutGeneratorLift.NormalDisk negative

def endInclusion (negative : Bool) (p : Ends negative) : Cylinder negative :=
  (if p.1 then 1 else 0,p.2)

def footAttachment (negative : Bool) (p : Ends negative) : Feet :=
  (p.1,tubeCutDisk negative p.2)

def feet (negative : Bool) : C(Feet,closedBall (0:E4) 1) where
  toFun p := ballCocore negative p.1 p.2
  continuous_toFun := continuous_prod_of_discrete_left.mpr fun b =>
    (ballCocore negative b).continuous

theorem injective_feet (negative : Bool) : Function.Injective (feet negative) := by
  rintro ⟨b,p⟩ ⟨c,q⟩ h
  cases b <;> cases c
  · exact congrArg (Prod.mk false) ((isClosedEmbedding_ballCocore negative false).injective h)
  · exact (disjoint_left.mp (disjoint_ballCocore negative) (mem_range_self p) ⟨q,h.symm⟩).elim
  · exact (disjoint_left.mp (disjoint_ballCocore negative) (mem_range_self q) ⟨p,h⟩).elim
  · exact congrArg (Prod.mk true) ((isClosedEmbedding_ballCocore negative true).injective h)

theorem isClosedEmbedding_feet (negative : Bool) : IsClosedEmbedding (feet negative) :=
  (feet negative).continuous.isClosedEmbedding (injective_feet negative)

theorem tube_end (negative : Bool) (p : Ends negative) :
    ballTube negative (endInclusion negative p) = feet negative (footAttachment negative p) := by
  rcases p with ⟨b,w⟩
  cases b
  · exact ballTube_zero negative w
  · exact ballTube_one negative w

/-- All tube/foot coincidences are the actual endpoint attachments,
including the entire closed transverse disks. -/
theorem tube_eq_feet_iff (negative : Bool) (x : Cylinder negative) (y : Feet) :
    ballTube negative x = feet negative y ↔
      ∃ a : Ends negative, endInclusion negative a=x ∧ footAttachment negative a=y := by
  rcases x with ⟨t,w⟩
  rcases y with ⟨b,p⟩
  constructor
  · intro h
    have ht := (ballTube_mem_ballCocore_iff negative b t w).mp ⟨p,h.symm⟩
    have he : ballTube negative (t,w) = feet negative (footAttachment negative (b,w)) := by
      rw [ht]
      exact tube_end negative (b,w)
    have hp : tubeCutDisk negative w = p :=
      (isClosedEmbedding_ballCocore negative b).injective (he.symm.trans h)
    exact ⟨(b,w),Prod.ext ht.symm rfl,Prod.ext rfl hp⟩
  · rintro ⟨a,ha,hb⟩
    rw [←ha,←hb]
    exact tube_end negative a

def dumbbellSet (negative : Bool) : Set (closedBall (0:E4) 1) :=
  range (ballTube negative) ∪ range (feet negative)

theorem isClosed_dumbbellSet (negative : Bool) : IsClosed (dumbbellSet negative) :=
  (isClosedEmbedding_ballTube negative).isClosed_range.union
    (isClosedEmbedding_feet negative).isClosed_range

def tubeInDumbbell (negative : Bool) : C(Cylinder negative,dumbbellSet negative) where
  toFun x := ⟨ballTube negative x,Or.inl (mem_range_self x)⟩
  continuous_toFun := (ballTube negative).continuous.subtype_mk _

def feetInDumbbell (negative : Bool) : C(Feet,dumbbellSet negative) where
  toFun x := ⟨feet negative x,Or.inr (mem_range_self x)⟩
  continuous_toFun := (feet negative).continuous.subtype_mk _

def representative (negative : Bool) : C(Cylinder negative ⊕ Feet,dumbbellSet negative) :=
  ⟨Sum.elim (tubeInDumbbell negative) (feetInDumbbell negative),
    (tubeInDumbbell negative).continuous.sumElim (feetInDumbbell negative).continuous⟩

theorem surjective_representative (negative : Bool) :
    Function.Surjective (representative negative) := by
  rintro ⟨x,hx⟩
  rcases hx with ⟨p,rfl⟩ | ⟨p,rfl⟩
  · exact ⟨Sum.inl p,rfl⟩
  · exact ⟨Sum.inr p,rfl⟩

theorem isQuotientMap_representative (negative : Bool) :
    IsQuotientMap (representative negative) :=
  IsQuotientMap.of_surjective_continuous (surjective_representative negative)
    (representative negative).continuous

theorem injective_tubeInDumbbell (negative : Bool) :
    Function.Injective (tubeInDumbbell negative) := by
  intro x y h
  exact (isClosedEmbedding_ballTube negative).injective (congrArg Subtype.val h)

theorem injective_feetInDumbbell (negative : Bool) :
    Function.Injective (feetInDumbbell negative) := by
  intro x y h
  exact injective_feet negative (congrArg Subtype.val h)

theorem representative_cross_iff (negative : Bool) (x : Cylinder negative) (y : Feet) :
    representative negative (Sum.inl x) = representative negative (Sum.inr y) ↔
      ∃ a : Ends negative, endInclusion negative a=x ∧ footAttachment negative a=y := by
  exact (Subtype.ext_iff).trans (tube_eq_feet_iff negative x y)

abbrev JoiningSpace (negative : Bool) :=
  AdjunctionSpace (endInclusion negative) (footAttachment negative)

/-- The whole geometric union with its subspace topology is exactly the
endpoint-disk attachment, without extra identifications. -/
def homeomorph (negative : Bool) : JoiningSpace negative ≃ₜ dumbbellSet negative :=
  adjunctionHomeomorphOfFibers (endInclusion negative) (footAttachment negative)
    (representative negative) (isQuotientMap_representative negative)
    (injective_tubeInDumbbell negative) (injective_feetInDumbbell negative)
    (representative_cross_iff negative)

theorem homeomorph_tube (negative : Bool) (x : Cylinder negative) :
    homeomorph negative (adjunctionCell (endInclusion negative) (footAttachment negative) x) =
      tubeInDumbbell negative x := rfl

theorem homeomorph_feet (negative : Bool) (x : Feet) :
    homeomorph negative (adjunctionLower (i:=endInclusion negative) (footAttachment negative) x) =
      feetInDumbbell negative x := rfl

def inclusion (negative : Bool) : C(JoiningSpace negative,closedBall (0:E4) 1) :=
  ⟨fun x => homeomorph negative x,
    continuous_subtype_val.comp (homeomorph negative).continuous⟩

theorem isClosedEmbedding_inclusion (negative : Bool) : IsClosedEmbedding (inclusion negative) :=
  (isClosed_dumbbellSet negative).isClosedEmbedding_subtypeVal.comp
    (homeomorph negative).isClosedEmbedding

theorem range_inclusion (negative : Bool) : range (inclusion negative) = dumbbellSet negative := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact (homeomorph negative p).property
  · intro hx
    exact ⟨(homeomorph negative).symm ⟨x,hx⟩,
      congrArg Subtype.val ((homeomorph negative).apply_symm_apply ⟨x,hx⟩)⟩

theorem inclusion_tube (negative : Bool) (x : Cylinder negative) :
    inclusion negative (adjunctionCell (endInclusion negative) (footAttachment negative) x) =
      ballTube negative x := rfl

theorem inclusion_feet (negative : Bool) (x : Feet) :
    inclusion negative (adjunctionLower (i:=endInclusion negative) (footAttachment negative) x) =
      feet negative x := rfl

end Poincare4D.CutDumbbell
