import Submission.P4D.Port436
import Submission.P4D.RegularFamilySpatialGluing

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual union of two open spatial domains, retaining both entire
original families and total local-homeomorphism regularity. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofHandleContract (RegularFamily)

namespace LashofSpatialPasting

variable {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q]

private def relativeDomain (U W : TopologicalSpace.Opens M) :
    TopologicalSpace.Opens W :=
  ⟨Subtype.val ⁻¹' U,U.isOpen.preimage continuous_subtype_val⟩

private def relativeFamily (U W : TopologicalSpace.Opens M)
    (f : RegularFamily P U Q) : RegularFamily P (relativeDomain U W) Q where
  eval := ⟨fun z => f.eval (z.1,⟨z.2.val.val,z.2.property⟩),
    f.eval.continuous.comp (continuous_fst.prodMk
      (((continuous_subtype_val.comp continuous_subtype_val).comp
        continuous_snd).subtype_mk _))⟩
  regular := by
    have hj : IsOpenEmbedding
        (fun x : relativeDomain U W => (⟨x.val.val,x.property⟩ : U)) :=
      IsOpenEmbedding.of_comp _ U.isOpen.isOpenEmbedding_subtypeVal
        (W.isOpen.isOpenEmbedding_subtypeVal.comp
          (relativeDomain U W).isOpen.isOpenEmbedding_subtypeVal)
    exact f.regular.comp
      ((Homeomorph.refl P).isOpenEmbedding.prodMap hj).isLocalHomeomorph

/-- Genuine whole-overlap agreement on the original domains produces a
regular family on their actual open union, with both pointwise formulas. -/
theorem exists_glue_union (U V : TopologicalSpace.Opens M)
    (f : RegularFamily P U Q) (g : RegularFamily P V Q)
    (hfg : ∀ (p : P) (x : M) (hxU : x ∈ U) (hxV : x ∈ V),
      f.eval (p,⟨x,hxU⟩) = g.eval (p,⟨x,hxV⟩)) :
    ∃ H : RegularFamily P ↥(U ⊔ V) Q,
      (∀ (p : P) (x : U), H.eval (p,⟨x.val,Or.inl x.property⟩) = f.eval (p,x)) ∧
      (∀ (p : P) (x : V), H.eval (p,⟨x.val,Or.inr x.property⟩) = g.eval (p,x)) := by
  let A : Bool → TopologicalSpace.Opens ↥(U ⊔ V) := fun b =>
    match b with
    | false => relativeDomain U (U ⊔ V)
    | true => relativeDomain V (U ⊔ V)
  let F : ∀ b, RegularFamily P (A b) Q := fun b =>
    match b with
    | false => relativeFamily U (U ⊔ V) f
    | true => relativeFamily V (U ⊔ V) g
  have hjoin : ∀ a b (p : P) (x : ↥(U ⊔ V)) (ha : x ∈ A a) (hb : x ∈ A b),
      (F a).eval (p,⟨x,ha⟩) = (F b).eval (p,⟨x,hb⟩) := by
    intro a b p x ha hb
    cases a <;> cases b
    · rfl
    · exact hfg p x.val ha hb
    · exact (hfg p x.val hb ha).symm
    · rfl
  have hcover : ∀ x : ↥(U ⊔ V), ∃ b, x ∈ A b := by
    intro x
    rcases x.property with hx | hx
    · exact ⟨false,hx⟩
    · exact ⟨true,hx⟩
  refine ⟨glue A F hjoin hcover,?_,?_⟩
  · intro p x
    exact glue_eval A F hjoin hcover false p
      ⟨⟨x.val,Or.inl x.property⟩,x.property⟩
  · intro p x
    exact glue_eval A F hjoin hcover true p
      ⟨⟨x.val,Or.inr x.property⟩,x.property⟩

end LashofSpatialPasting
