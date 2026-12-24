import Submission.P4D.Port436
import Submission.P4D.WholeDomainDescent
import Submission.P4D.WholeDomainContractionEndpoints

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofFormalSpatialGerms
open LashofAmbientFormalContraction (parameterWithTime atTime)
open LashofWholeDomainContractionEndpoints (origin_subset)

namespace LashofWholeDomainContraction
variable {E A B Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Q] [ChartedSpace E Q]
  {K : Set E} (h0K : (0:E) ∈ K) (hK : IsCompact K) (hconv : Convex ℝ K)

/-- One true whole-K contraction, natural for every parameter map. -/
theorem contractGerm_reparam
    (F : FormalGerm (E := E) A E Q K) (q : C(B,A)) :
    contractGerm h0K hK hconv (reparam F q) =
      reparam (contractGerm h0K hK hconv F) (parameterWithTime q) := by
  obtain ⟨R,_hRtop,hR,hRF⟩ := LashofFormalDiskNeighborhood.exists_convex_representative
    hK hconv F ⊤ (fun _ _ => mem_univ _)
  rw [← hRF,contractGerm_germ h0K hK hconv R hR]
  change contractGerm h0K hK hconv (germ (R.reparam q)) =
    germ ((contract h0K R hR).reparam (parameterWithTime q))
  rw [contractGerm_germ h0K hK hconv (R.reparam q) hR]
  exact Quotient.sound (LashofWholeDomainContractionEndpoints.contract_reparam_agrees h0K R hR q)

/-- The original all-K endpoint is exactly normalized extension of its
actual restriction to the center, not only agreement at the center. -/
theorem contractGerm_one (F : FormalGerm (E := E) A E Q K) :
    reparam (contractGerm h0K hK hconv F) (atTime 1) =
      LashofNormalizedFormalExtension.extension K (restrict (origin_subset h0K) F) := by
  obtain ⟨R,_hRtop,hR,hRF⟩ := LashofFormalDiskNeighborhood.exists_convex_representative
    hK hconv F ⊤ (fun _ _ => mem_univ _)
  rw [← hRF,contractGerm_germ h0K hK hconv R hR]
  exact Quotient.sound (LashofWholeDomainContractionEndpoints.one_agrees_extension h0K R hR)

#print axioms contractGerm_reparam
#print axioms contractGerm_one
end LashofWholeDomainContraction
