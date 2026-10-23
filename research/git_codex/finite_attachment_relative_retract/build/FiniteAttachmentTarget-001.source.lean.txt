import AdjunctionRelativeAssembly

noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteAttachmentRelativeRetract
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Homotopy

universe u v w x
variable {κ : Type u} {A : κ → Type v} {B : κ → Type w} {X : Type x}
variable [∀ j, TopologicalSpace (A j)] [∀ j, TopologicalSpace (B j)]
variable [TopologicalSpace X]

/-- Topological coproduct inclusion, preserving the original index. -/
def totalInclusion (i : ∀ j, C(A j, B j)) : C((Σ j, A j), (Σ j, B j)) :=
  ⟨fun a => ⟨a.1, i a.1 a.2⟩, continuous_sigma fun j =>
    continuous_sigmaMk.comp (i j).continuous⟩

/-- Simultaneous attaching map on the same coproduct of attaching domains. -/
def totalAttaching (f : ∀ j, C(A j, X)) : C((Σ j, A j), X) :=
  ⟨fun a => f a.1 a.2, continuous_sigma fun j => (f j).continuous⟩

abbrev FamilySpace (i : ∀ j, C(A j, B j)) (f : ∀ j, C(A j, X)) :=
  AdjunctionSpace (totalInclusion i) (totalAttaching f)

def familyCell (i : ∀ j, C(A j, B j)) (f : ∀ j, C(A j, X))
    (j : κ) (b : B j) : FamilySpace i f :=
  adjunctionCell (totalInclusion i) (totalAttaching f) ⟨j,b⟩

def familyLower (i : ∀ j, C(A j, B j)) (f : ∀ j, C(A j, X))
    (z : X) : FamilySpace i f := adjunctionLower (i := totalInclusion i) (totalAttaching f) z

def familySpine (i : ∀ j, C(A j, B j)) (f : ∀ j, C(A j, X))
    (K : ∀ j, Set (B j)) (P : Set X) : Set (FamilySpace i f) :=
  familyLower i f '' P ∪ ⋃ j, familyCell i f j '' K j

def finiteAttachmentRelativeRetractTarget : Prop :=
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

end Poincare4D.FiniteAttachmentRelativeRetract
