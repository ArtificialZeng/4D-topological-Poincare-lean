import Submission.P4D.Port436
import Submission.P4D.FinalAssembly
import Submission.P4D.SourceChartDifferential

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Endpoint identification of DeepSeek's existing original formal source isotopy.
No isotopy or radial geometry is reconstructed here. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofFormalSpatialGerms
namespace LashofOriginalShellComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M Q P : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace Q] [ChartedSpace E Q] [TopologicalSpace P]
  {C K : Set M}

def atTime (t : unitInterval) : C(P, P × unitInterval) :=
  ⟨fun p => (p,t),by fun_prop⟩

/-- The actual physical endpoint of DS027 is the already-proved source-chart
pullback of the original formal representative, on its actual tangent source. -/
theorem isotopy_time_agrees_pullback
    (F : FormalRepresentative (E := E) P M Q C) (hKC : K ⊆ C)
    (Ht : unitInterval → M ≃ₜ M)
    (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (hC : ∀ t, Ht t '' C = C)
    (hfix : ∀ t x, x ∉ K → Ht t x = x) (t : unitInterval) :
    UniformlyAgree
      ((DS027.Gdef F.contains hKC hcont hC hfix).reparam (atTime t))
      (LashofFormalSourceChart.pullbackRepresentativeTo
        (Ht t).toOpenPartialHomeomorph (subset_univ C)
        (fun _ hx => (hC t) ▸ mem_image_of_mem (Ht t) hx) F) := by
  let G := (DS027.Gdef F.contains hKC hcont hC hfix).reparam (atTime t)
  let B := LashofFormalSourceChart.pullbackRepresentativeTo
    (Ht t).toOpenPartialHomeomorph (subset_univ C)
    (fun _ hx => (hC t) ▸ mem_image_of_mem (Ht t) hx) F
  have hFB : F.domain ≤ B.domain := by
    intro x hx
    exact ⟨mem_univ x,DS027.domain_invariance F.contains hKC hC hfix t x hx⟩
  refine ⟨F.domain,F.contains,le_rfl,hFB,G.map.source,
    G.map.open_source,G.map.section_mem_source,?_⟩
  intro z hz
  change z ∈ G.map.source ∧ totalInclusion (E := E) hFB z ∈ B.map.source ∧
    G.map.toFun z = B.map.toFun (totalInclusion (E := E) hFB z)
  refine ⟨hz,?_,?_⟩
  · change _ ∈ Set.univ ∧ _ ∈ F.map.source
    exact ⟨mem_univ _,hz⟩
  · rfl

#print axioms isotopy_time_agrees_pullback
end LashofOriginalShellComparison
