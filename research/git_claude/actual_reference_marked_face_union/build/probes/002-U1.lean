import OriginalReferenceAdjunctionTarget
import DifferentialGeometry.Topology.Attachment.AdjunctionHomeomorph

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualReferenceFaceUnionProof
open DifferentialGeometry.Topology

/-! ## Gluing two compact faces by the DG quotient universal property -/

section Glue
variable {L R A X Y : Type*} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace X] [TopologicalSpace Y]

/-- The sum of two face maps, onto the literal union of their images. -/
def toUnion (a₂ : L → X) (a₃ : R → X) : L ⊕ R → (range a₂ ∪ range a₃ : Set X) :=
  Sum.elim (fun x => ⟨a₂ x, Or.inl ⟨x, rfl⟩⟩) (fun y => ⟨a₃ y, Or.inr ⟨y, rfl⟩⟩)

theorem isQuotientMap_toUnion [CompactSpace L] [CompactSpace R] [T2Space X] {a₂ : L → X} {a₃ : R → X}
    (h₂ : Continuous a₂) (h₃ : Continuous a₃) : IsQuotientMap (toUnion a₂ a₃) := by
  have hc : Continuous (toUnion a₂ a₃) := (h₂.subtype_mk _).sumElim (h₃.subtype_mk _)
  have hs : Surjective (toUnion a₂ a₃) := by
    rintro ⟨_, ⟨x, rfl⟩ | ⟨y, rfl⟩⟩
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr y, rfl⟩
  exact hc.isClosedMap.isQuotientMap hc hs

/-- **Gluing.** Two pairs of injective continuous maps of the SAME compact faces, with the SAME cross fibres over
a seam `A`, have homeomorphic unions. This is DG `adjunctionHomeomorphOfFibers` applied twice, then composed. -/
theorem exists_union_homeomorph [CompactSpace L] [CompactSpace R] [T2Space X] [T2Space Y]
    (l : A → L) (r : A → R) {a₂ : L → X} {a₃ : R → X} {b₂ : L → Y} {b₃ : R → Y}
    (ha₂ : Continuous a₂) (ha₃ : Continuous a₃) (hb₂ : Continuous b₂) (hb₃ : Continuous b₃)
    (ia₂ : Injective a₂) (ia₃ : Injective a₃) (ib₂ : Injective b₂) (ib₃ : Injective b₃)
    (ca : ∀ x y, a₂ x = a₃ y ↔ ∃ z, l z = x ∧ r z = y)
    (cb : ∀ x y, b₂ x = b₃ y ↔ ∃ z, l z = x ∧ r z = y) :
    ∃ Q : (range a₂ ∪ range a₃ : Set X) ≃ₜ (range b₂ ∪ range b₃ : Set Y),
      ∀ s : L ⊕ R, Q (toUnion a₂ a₃ s) = toUnion b₂ b₃ s := by
  let Φa := adjunctionHomeomorphOfFibers l r (toUnion a₂ a₃) (isQuotientMap_toUnion ha₂ ha₃)
    (fun x x' h => ia₂ (congrArg Subtype.val h)) (fun y y' h => ia₃ (congrArg Subtype.val h))
    (fun x y => Subtype.ext_iff.trans (ca x y))
  let Φb := adjunctionHomeomorphOfFibers l r (toUnion b₂ b₃) (isQuotientMap_toUnion hb₂ hb₃)
    (fun x x' h => ib₂ (congrArg Subtype.val h)) (fun y y' h => ib₃ (congrArg Subtype.val h))
    (fun x y => Subtype.ext_iff.trans (cb x y))
  refine ⟨Φa.symm.trans Φb, fun s => ?_⟩
  have h : Φa.symm (toUnion a₂ a₃ s) = adjunctionMk l r s := by
    rw [Homeomorph.symm_apply_eq]; rfl
  show Φb (Φa.symm (toUnion a₂ a₃ s)) = _
  rw [h]; rfl

end Glue

end Poincare4D.ActualReferenceFaceUnionProof
