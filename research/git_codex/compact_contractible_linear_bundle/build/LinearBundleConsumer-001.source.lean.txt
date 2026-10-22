import CompactContractibleLinear

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Bundle Set Topology
namespace Poincare4D.CompactContractibleLinearBundle

/-- Expanded original consumer, with only the raw topological vector-bundle hypotheses. -/
theorem exact_original_vector_bundle_consumer
    (B : Type*) [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [ContractibleSpace B] (E : B → Type*)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℝ ℂ E] :
    ∃ e : Trivialization ℂ (π ℂ E), e.baseSet = univ ∧ e.IsLinear ℝ :=
  compactContractibleLinearTarget_holds B E

/-- The global coordinates yield actual continuous linear equivalences on every fibre. -/
theorem actual_global_linear_coordinates
    (B : Type*) [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [ContractibleSpace B] (E : B → Type*)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℝ ℂ E] :
    ∃ e : Trivialization ℂ (π ℂ E), e.baseSet = univ ∧ e.IsLinear ℝ ∧
      ∀ b, ∃ L : E b ≃L[ℝ] ℂ, ∀ v, L v = (e ⟨b,v⟩).2 := by
  obtain ⟨e,he,hl⟩ := exact_original_vector_bundle_consumer B E
  letI := hl
  refine ⟨e,he,hl,fun b => ?_⟩
  have hb : b ∈ e.baseSet := he ▸ mem_univ b
  exact ⟨e.continuousLinearEquivAt ℝ b hb,fun _ => rfl⟩

#print axioms exact_original_vector_bundle_consumer
#print axioms actual_global_linear_coordinates
end Poincare4D.CompactContractibleLinearBundle
