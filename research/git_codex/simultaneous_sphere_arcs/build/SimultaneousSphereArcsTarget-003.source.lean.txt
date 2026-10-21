import CleanSphereSheetArcs

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped unitInterval
namespace Poincare4D.SimultaneousSphereArcs
open CleanSphereArcs ActualWhitneyCircle
universe u

/-- Actual finite endpoint-network target: all whole arc traces are mutually
disjoint, not just their interiors. No ambient homeomorphism is an input. -/
def simultaneousSphereArcsTarget : Prop :=
  ∀ (Idx : Type) [Fintype Idx] (e : Idx ⊕ Idx → SphereTwo), Injective e →
    ∃ γ : Idx → C(unitInterval,SphereTwo),
      (∀ i, Injective (γ i)) ∧
      (∀ i, γ i 0=e (Sum.inl i)) ∧ (∀ i, γ i 1=e (Sum.inr i)) ∧
      Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j)))

def boundaryTrace {V : Type u} [TopologicalSpace V] (A : CleanArcPair V) : Set V :=
  range A.left ∪ range A.right

/-- Exactly one representative from each matching orbit of the actual finite
sheet intersection, with simultaneous clean boundaries on the original maps. -/
def simultaneousSheetArcsTarget : Prop :=
  ∀ (V : Type u) [TopologicalSpace V] [T2Space V] (f g : C(SphereTwo,V)),
    Injective f → Injective g → (range f ∩ range g).Finite →
    ∀ (mate : ↥(range f ∩ range g : Set V) → ↥(range f ∩ range g : Set V)),
      Involutive mate → (∀ x, mate x≠x) →
      ∃ R : Set ↥(range f ∩ range g : Set V),
        (∀ x, (x∈R ∨ mate x∈R) ∧ ¬(x∈R ∧ mate x∈R)) ∧
        ∃ A : R → CleanArcPair V,
          (∀ i, SphereSheetArcConclusion f g i.val.val (mate i.val).val (A i)) ∧
          Pairwise (fun i j => Disjoint (boundaryTrace (A i)) (boundaryTrace (A j)))

end Poincare4D.SimultaneousSphereArcs
