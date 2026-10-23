import FiniteAttachmentTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteAttachmentRelativeRetract
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Homotopy
universe u v w x

def finiteAttachmentRelativeRetractRawType : Prop :=
  ∀ (κ : Type u) [Finite κ] (A : κ → Type v) (B : κ → Type w) (X : Type x)
    [∀ j, TopologicalSpace (A j)] [∀ j, TopologicalSpace (B j)] [TopologicalSpace X]
    [∀ j, CompactSpace (A j)] [∀ j, T2Space (B j)] [T2Space X]
    (i : ∀ j, C(A j, B j)) (f : ∀ j, C(A j, X))
    (_hi : ∀ j, Injective (i j)) (_hf : ∀ j, Injective (f j))
    (_hdisj : Pairwise (fun j k => Disjoint (range (f j)) (range (f k))))
    (K : ∀ j, Set (B j)) (_hK : ∀ j, IsClosed (K j)) (P : Set X)
    (_Dchild : ∀ j, StrongDeformationRetract (K j ∪ range (i j)))
    (_Dparent : StrongDeformationRetract P)
    (_hattach : ∀ j a, i j a ∈ K j → f j a ∈ P),
    Nonempty (StrongDeformationRetract (familySpine i f K P))


example : finiteAttachmentRelativeRetractRawType.{u,v,w,x} =
    finiteAttachmentRelativeRetractTarget.{u,v,w,x} := rfl

end Poincare4D.FiniteAttachmentRelativeRetract
