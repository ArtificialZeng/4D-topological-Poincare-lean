import FiniteAttachmentCoproduct
import FiniteAttachmentRawType

noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteAttachmentRelativeRetract
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Homotopy

universe u v w x
variable {κ : Type u} {A : κ → Type v} {B : κ → Type w} {X : Type x}
variable [∀ j, TopologicalSpace (A j)] [∀ j, TopologicalSpace (B j)]
variable [TopologicalSpace X]

/-- The two-phase construction's core is exactly the simultaneous family's
original parent-plus-child spine, with the component labels retained. -/
theorem finalCore_eq_familySpine (i : ∀ j, C(A j, B j)) (f : ∀ j, C(A j, X))
    (K : ∀ j, Set (B j)) (P : Set X) :
    ActualTwoBlockRelativeCollapse.Generic.finalCore (totalInclusion i) (totalAttaching f) (totalCore K) P =
      familySpine i f K P := by
  ext q
  constructor
  · rintro (⟨⟨j,b⟩,hb,hq⟩ | ⟨z,hz,hq⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨j,b,hb,hq⟩)
    · exact Or.inl ⟨z,hz,hq⟩
  · rintro (⟨z,hz,hq⟩ | hq)
    · exact Or.inr ⟨z,hz,hq⟩
    · obtain ⟨j,b,hb,hbq⟩ := mem_iUnion.mp hq
      exact Or.inl ⟨⟨j,b⟩,hb,hbq⟩

variable [Finite κ] [∀ j, CompactSpace (A j)] [∀ j, T2Space (B j)] [T2Space X]

/-- Exact aggregate-injectivity form, for consumers that already proved the
original simultaneous attaching map injective. No redundant separation proof
or change of quotient is required. -/
theorem exists_family_relative_retract_of_total_injective
    (i : ∀ j, C(A j, B j)) (f : ∀ j, C(A j, X))
    (hi : ∀ j, Injective (i j)) (hf : Injective (totalAttaching f))
    (K : ∀ j, Set (B j)) (hK : ∀ j, IsClosed (K j)) (P : Set X)
    (Dchild : ∀ j, StrongDeformationRetract (K j ∪ range (i j)))
    (Dparent : StrongDeformationRetract P)
    (hattach : ∀ j a, i j a ∈ K j → f j a ∈ P) :
    Nonempty (StrongDeformationRetract (familySpine i f K P)) := by
  obtain ⟨D⟩ := ActualTwoBlockRelativeCollapse.Generic.exists_adjunction_relative_retract
    (totalInclusion i) (totalAttaching f) (totalInclusion_injective i hi) hf
    (totalCore K) (isClosed_totalCore K hK) P
    (totalChildRetract i K Dchild) Dparent (fun a ha => hattach a.1 a.2 ha)
  exact ⟨D.congr (finalCore_eq_familySpine i f K P)⟩

theorem finiteAttachmentRelativeRetractTarget_holds :
    finiteAttachmentRelativeRetractTarget.{u,v,w,x} := by
  intro κ _ A B X _ _ _ _ _ _ i f hi hf hdisj K hK P Dchild Dparent hattach
  exact exists_family_relative_retract_of_total_injective i f hi
    (totalAttaching_injective f hf hdisj) K hK P Dchild Dparent hattach

end Poincare4D.FiniteAttachmentRelativeRetract
