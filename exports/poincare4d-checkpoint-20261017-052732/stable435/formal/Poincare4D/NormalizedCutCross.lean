import Poincare4D.ExtendedCrossArms
import DifferentialGeometry.Topology.Attachment.AdjunctionHomeomorph

/-! The explicit two-arm collar quotient is the entire extended crossing.
The homeomorphism follows from the complete actual representative fibres. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutParentCross
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing KinkyPlumbing

abbrev NormalizedCutSpace (negative : Bool) :=
  AdjunctionSpace (localPorts negative) cylinderPorts

def localMap (negative : Bool) (p : LocalPatch negative) : ExtendedCross :=
  ⟨closedRealization negative (by norm_num : normalRadius ≤ portRadius) p,by
    have hp := (closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius) p).property
    rcases hp with hp | hp
    · exact Or.inl ⟨hp.1.trans (by norm_num : portRadius ≤ 1),hp.2⟩
    · exact Or.inr ⟨hp.1,hp.2.trans (by norm_num : portRadius ≤ 1)⟩⟩

def armChart (negative : Bool) (p : Arms) : ExtendedCross :=
  ⟨armMap negative p,armMap_mem_extended negative p⟩

theorem continuous_localMap (negative : Bool) : Continuous (localMap negative) :=
  (continuous_subtype_val.comp
    (closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).continuous).subtype_mk _

theorem injective_localMap (negative : Bool) : Function.Injective (localMap negative) := by
  intro p q h
  exact (closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).injective
    (Subtype.ext (congrArg (fun x : ExtendedCross => (x : Ambient)) h))

theorem continuous_armChart (negative : Bool) : Continuous (armChart negative) :=
  (continuous_armMap negative).subtype_mk _

theorem injective_armChart (negative : Bool) : Function.Injective (armChart negative) := by
  intro p q h
  exact injective_armMap negative (congrArg Subtype.val h)

def representative (negative : Bool) : LocalPatch negative ⊕ Arms → ExtendedCross :=
  Sum.elim (localMap negative) (armChart negative)

theorem continuous_representative (negative : Bool) : Continuous (representative negative) :=
  (continuous_localMap negative).sumElim (continuous_armChart negative)

theorem surjective_representative (negative : Bool) : Function.Surjective (representative negative) := by
  intro p
  have hp := Eq.mp (congrArg (fun S : Set Ambient => (p : Ambient) ∈ S)
    (extendedCross_eq_union negative)) p.property
  rcases hp with hp | ⟨q,hq⟩
  · refine ⟨Sum.inl ((closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).symm ⟨p,hp⟩),?_⟩
    apply Subtype.ext
    exact congrArg (fun x : closedCrossSet normalRadius portRadius => (x : Ambient))
      ((closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply ⟨p,hp⟩)
  · exact ⟨Sum.inr q,Subtype.ext hq⟩

theorem isQuotientMap_representative (negative : Bool) :
    IsQuotientMap (representative negative) :=
  IsQuotientMap.of_surjective_continuous (surjective_representative negative)
    (continuous_representative negative)

theorem representative_cross_iff (negative : Bool) (p : LocalPatch negative) (q : Arms) :
    localMap negative p = armChart negative q ↔
      ∃ a : Ports, localPorts negative a = p ∧ cylinderPorts a = q := by
  constructor
  · intro h
    have he := congrArg (fun x : ExtendedCross => (x : Ambient)) h
    change closedRealization negative (by norm_num : normalRadius ≤ portRadius) p = armMap negative q at he
    have hq : armMap negative q ∈ closedCrossSet normalRadius portRadius := by
      rw [← he]
      exact (closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius) p).property
    obtain ⟨a,ha⟩ := arm_overlap_exhausted negative q hq
    refine ⟨a,?_,ha⟩
    apply (closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).injective
    apply Subtype.ext
    change closedRealization negative (by norm_num : normalRadius ≤ portRadius) (localPorts negative a) =
      closedRealization negative (by norm_num : normalRadius ≤ portRadius) p
    rw [← armMap_zero,ha]
    exact he.symm
  · rintro ⟨a,rfl,rfl⟩
    exact Subtype.ext (armMap_zero negative a).symm

/-- Concrete absorption of both whole solid-torus collars. -/
def normalizedHomeomorph (negative : Bool) : NormalizedCutSpace negative ≃ₜ ExtendedCross :=
  adjunctionHomeomorphOfFibers (localPorts negative) cylinderPorts (representative negative)
    (isQuotientMap_representative negative) (injective_localMap negative)
    (injective_armChart negative) (representative_cross_iff negative)

@[simp] theorem normalizedHomeomorph_local (negative : Bool) (p : LocalPatch negative) :
    normalizedHomeomorph negative (adjunctionCell (localPorts negative) cylinderPorts p) =
      localMap negative p := rfl

@[simp] theorem normalizedHomeomorph_arm (negative : Bool) (p : Arms) :
    normalizedHomeomorph negative (adjunctionLower (i:=localPorts negative) cylinderPorts p) =
      armChart negative p := rfl

end Poincare4D.CutParentCross
