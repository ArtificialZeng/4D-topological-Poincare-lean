import FiniteMixedPlumbingTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteMixedPlumbing
open Set Function Topology
open scoped Classical

/-- Apply Mathlib's finite Hausdorff separation to the literal injective
physical center map. No metric, nonempty index type, or extra source labels. -/
theorem finite_injective_open_separation {X ι : Type} [TopologicalSpace X]
    [T2Space X] [Finite ι] (c : ι → X) (hc : Injective c) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, c i∈U i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  obtain ⟨V,hV,hDisj⟩ := (Set.finite_range c).t2_separation
  refine ⟨fun i => V (c i),fun i => (hV (c i)).2,fun i => (hV (c i)).1,?_⟩
  intro i j hij
  exact hDisj (mem_range_self i) (mem_range_self j) (hc.ne hij)

end Poincare4D.ActualOriginalFiniteMixedPlumbing
#print axioms Poincare4D.ActualOriginalFiniteMixedPlumbing.finite_injective_open_separation
