import ComponentFibers
import Mathlib.Topology.UnitInterval

/-! Independent nonvacuity check: the branch fiber can be an entire interval.
This checks the scope of the quotient theorem, not any Casson geometry. -/
noncomputable section
set_option autoImplicit false
namespace DecompositionReview
open Set CassonDecompositionEnds

def intervalRegions : Regions (width := fun _ => 1) (fun _ x => x) unitInterval where
  region _ _ := univ
  compact _ _ := isCompact_univ
  nonempty _ _ := Set.univ_nonempty
  nested _ _ := Subset.rfl
  disjoint _ := by
    intro i j hij
    exact False.elim (hij (Subsingleton.elim _ _))

def intervalBranch : Branch (width := fun _ => 1) (fun _ x => x) :=
  ⟨fun _ => 0, fun _ => rfl⟩

theorem whole_interval_fiber : intervalRegions.branchFiber intervalBranch = univ := by
  ext x
  simp [Regions.branchFiber, intervalRegions]

theorem endpoints_distinct : (0 : unitInterval) ≠ 1 := by
  intro h
  have h' := congrArg (fun x : unitInterval => (x : ℝ)) h
  norm_num at h'

theorem endpoints_identified :
    intervalRegions.quotientMap 0 = intervalRegions.quotientMap 1 := by
  apply (intervalRegions.quotientMap_eq_iff _ _).mpr
  exact Or.inr (fun _ => ⟨0, mem_univ _, mem_univ _⟩)

theorem whole_interval_component :
    connectedComponentIn intervalRegions.limitSet (intervalRegions.branchPoint intervalBranch) =
      univ := by
  rw [← intervalRegions.branchFiber_eq_connectedComponentIn
    (fun _ _ => isConnected_univ) intervalBranch]
  exact whole_interval_fiber

#print axioms whole_interval_fiber
#print axioms endpoints_distinct
#print axioms endpoints_identified
#print axioms whole_interval_component
end DecompositionReview
