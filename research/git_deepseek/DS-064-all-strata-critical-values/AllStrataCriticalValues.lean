import AllStrataCriticalValueContract

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.HCAllStrataCriticalValueContract
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- Checkpoint 1: the finite union of the three original critical-value sets is
exactly the set of values realised by an actual critical point of one of the three
original strata with value in the original slab `Icc u v`. -/
theorem exact_membership_checkpoint (F : JointFamily U g f₀ f₁ u v N) :
    ExactMembershipCheckpoint F := by
  intro c
  simp only [allCriticalValues, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_image]
  constructor
  · rintro ((h | h) | h)
    · obtain ⟨x, hx, hc⟩ := h
      exact Or.inl ⟨x, hx.1, hx.2, hc⟩
    · obtain ⟨x, hx, hc⟩ := h
      exact Or.inr (Or.inl ⟨x, hx.1, hx.2, hc⟩)
    · obtain ⟨x, hx, hc⟩ := h
      exact Or.inr (Or.inr ⟨x, hx.1, hx.2, hc⟩)
  · rintro (⟨x, hv, hcrit, hc⟩ | ⟨x, hv, hcrit, hc⟩ | ⟨x, hv, hcrit, hc⟩)
    · exact Or.inl (Or.inl ⟨x, ⟨hv, hcrit⟩, hc⟩)
    · exact Or.inl (Or.inr ⟨x, ⟨hv, hcrit⟩, hc⟩)
    · exact Or.inr ⟨x, ⟨hv, hcrit⟩, hc⟩

end Poincare4D.HCAllStrataCriticalValueContract

#print axioms Poincare4D.HCAllStrataCriticalValueContract.exact_membership_checkpoint
