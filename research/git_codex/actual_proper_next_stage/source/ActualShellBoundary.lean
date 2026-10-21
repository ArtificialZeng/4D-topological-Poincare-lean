import ActualShellLocalCharts
import ClosedShellFrontier

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualProperNextStage
open ProperCobordism OriginalCountableMorseDecomposition
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles ActualStrictPhysicalTails
  ActualPhysicalCompactCuts ActualOppositePhysicalFrontier

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- Interior of the FULL original adjacent physical shell: no old tail or
level slab is substituted for either of the two physical tails. -/
theorem actual_shell_interior (F : CofinalFamily R) (n : ℕ) :
    interior (actualShell F (n+1) (n+2)) =
      interior (physicalTail F (n+1)) \ physicalTail F (n+2) := by
  exact ClosedShellFrontier.interior_shell (physicalTail_regularClosed F (n+1))

/-- Both original cuts, and ONLY those cuts, are the ambient-W frontier of
the full finite shell. Physical-bottom/top corners are retained in both. -/
theorem actual_shell_frontier (F : CofinalFamily R) (n : ℕ) :
    frontier (actualShell F (n+1) (n+2)) =
      frontier (physicalTail F (n+1)) ∪ frontier (physicalTail F (n+2)) := by
  exact ClosedShellFrontier.frontier_shell (physicalTail_closed F (n+1))
    (physicalTail_regularClosed F (n+1)) (physicalTail_next_subset_interior F (n+1))

/-- Actual consecutive cuts are disjoint inside the original W, internally
from strict physical nesting; no boundary-disjointness premise is added. -/
theorem actual_shell_boundaries_disjoint (F : CofinalFamily R) (n : ℕ) :
    Disjoint (frontier (physicalTail F (n+1))) (frontier (physicalTail F (n+2))) :=
  ClosedShellFrontier.disjoint_shell_boundaries (physicalTail_closed F (n+1))
    (physicalTail_regularClosed F (n+1)) (physicalTail_next_subset_interior F (n+1))

/-- Every actual shell-frontier point has a true R5 halfspace chart away from
the physical ends, and a true physical two-face corner chart at either end.
These are charts of the ENTIRE shell, with formulae on the WHOLE open source. -/
theorem actual_adjacent_shell_pair_atlas (F : CofinalFamily R) (n : ℕ) :
    let S := actualShell F (n+1) (n+2)
    let B : Set (CappedCylinder (U:Set P)) := range (bottom (U:Set P))
    let T : Set (CappedCylinder (U:Set P)) := range (top (U:Set P))
    (∀x∈frontier S,x∉B → x∉T →
      ∃φ : OpenPartialHomeomorph (ℝ×(Fin 4→ℝ)) (CappedCylinder (U:Set P)),
        x∈φ.target ∧ ∀y∈φ.source,(φ y∈S ↔ y.1≤0) ∧ φ y∉B ∧ φ y∉T) ∧
    (∀x∈frontier S,x∈B →
      ∃φ : OpenPartialHomeomorph ((ℝ×(Fin 3→ℝ))×Ici (0:ℝ)) (CappedCylinder (U:Set P)),
        x∈φ.target ∧ ∀y∈φ.source,(φ y∈S ↔ y.1.1≤0) ∧
          (φ y∈B ↔ (y.2:ℝ)=0) ∧ φ y∉T) ∧
    (∀x∈frontier S,x∈T →
      ∃φ : OpenPartialHomeomorph ((ℝ×(Fin 3→ℝ))×Ici (0:ℝ)) (CappedCylinder (U:Set P)),
        x∈φ.target ∧ ∀y∈φ.source,(φ y∈S ↔ y.1.1≤0) ∧
          (φ y∈T ↔ (y.2:ℝ)=0) ∧ φ y∉B) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro x hx hxB hxT
    rw [actual_shell_frontier] at hx
    exact hx.elim (fun h=>outer_shell_real_chart F n h hxB hxT)
      (fun h=>inner_shell_real_chart F n h hxB hxT)
  · intro x hx hxB
    rw [actual_shell_frontier] at hx
    exact hx.elim (fun h=>outer_shell_bottom_chart F n h hxB)
      (fun h=>inner_shell_bottom_chart F n h hxB)
  · intro x hx hxT
    rw [actual_shell_frontier] at hx
    exact hx.elim (fun h=>outer_shell_top_chart F n h hxT)
      (fun h=>inner_shell_top_chart F n h hxT)

end Poincare4D.ActualProperNextStage
