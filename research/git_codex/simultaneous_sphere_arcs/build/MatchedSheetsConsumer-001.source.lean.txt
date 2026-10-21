import SimultaneousMatchedSheets

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped unitInterval
namespace Poincare4D.SimultaneousSphereArcs
open CleanSphereArcs ActualWhitneyCircle
universe u

/-- Raw expanded original-sheet consumer. The only matching input is a
fixed-point-free involution on the actual finite common image. -/
theorem actualMatchedSheetsConsumer
    (V : Type u) [TopologicalSpace V] [T2Space V] (f g : C(SphereTwo,V))
    (hf : Injective f) (hg : Injective g) (hfinite : (range f ∩ range g).Finite)
    (mate : ↥(range f ∩ range g : Set V) → ↥(range f ∩ range g : Set V))
    (hm : Involutive mate) (hn : ∀ x, mate x≠x) :
    ∃ R : Set ↥(range f ∩ range g : Set V),
      (∀ x, (x∈R ∨ mate x∈R) ∧ ¬(x∈R ∧ mate x∈R)) ∧
      ∃ A : R → CleanArcPair V,
        (∀ i,
          (A i).left 0=i.val.val ∧ (A i).left 1=(mate i.val).val ∧
          (A i).right 0=i.val.val ∧ (A i).right 1=(mate i.val).val ∧
          (∀ t, (A i).left t∈range f) ∧ (∀ t, (A i).right t∈range g) ∧
          (∀ t, t≠0 → t≠1 → (A i).left t∉range f ∩ range g) ∧
          (∀ t, t≠0 → t≠1 → (A i).right t∉range f ∩ range g)) ∧
        Pairwise (fun i j =>
          Disjoint (range (A i).left ∪ range (A i).right)
            (range (A j).left ∪ range (A j).right)) :=
  simultaneousSheetArcsTarget_holds V f g hf hg hfinite mate hm hn

end Poincare4D.SimultaneousSphereArcs

#print axioms Poincare4D.SimultaneousSphereArcs.actualMatchedSheetsConsumer
