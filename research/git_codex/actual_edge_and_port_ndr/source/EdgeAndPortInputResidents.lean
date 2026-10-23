import EdgeAndPortNDRTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualEdgeAndPortNDR
open Set Topology unitInterval GlobalSelfPlumbing
open ActualReembeddingContract ActualAttachingCoreNDR ActualMultiportCoreNDR ActualCornerEdgeNDR

theorem edgeAndPorts_nonempty (n : ℕ) (sign : Fin n → Bool) : (edgeAndPorts sign).Nonempty := by
  obtain ⟨b,hb⟩ := actual_edge_nonempty n sign
  exact ⟨b,Or.inl hb⟩

/-- Both the incoming edge and an outgoing original port core actually occur. -/
theorem one_kink_input_resident :
    (edge (fun _ : Fin 1=>false)).Nonempty ∧
      (allOriginalCores (fun _ : Fin 1=>false)).Nonempty := by
  refine ⟨actual_edge_nonempty 1 (fun _=>false),?_⟩
  exact ⟨originalPositiveTube (fun _ : Fin 1=>false) 0
    (0,ExplicitFiniteGeneratorTubes.center (fun _ : Fin 1=>false) 0),0,0,rfl⟩

#print axioms one_kink_input_resident
end Poincare4D.ActualEdgeAndPortNDR
