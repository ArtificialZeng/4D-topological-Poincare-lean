import Submission.P4D.Port436
import Submission.P4D.WholeDomainContraction
import Submission.P4D.FormalDiskNeighborhood

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The contraction on genuine compact convex spatial germs. All choices
are proved independent using a convex neighborhood of the entire set. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofFormalSpatialGerms
open LashofAmbientFormalContraction (atTime)

namespace LashofWholeDomainContraction
variable {E A Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace A] [TopologicalSpace Q] [ChartedSpace E Q]
  {K : Set E} (h0K : (0:E) ∈ K) (hK : IsCompact K) (hconv : Convex ℝ K)

include hK hconv

/-- Uniform original agreement over all K survives all contraction times. -/
theorem contract_agrees
    (R S : FormalRepresentative (E := E) A E Q K)
    (hR : Convex ℝ (R.domain : Set E)) (hS : Convex ℝ (S.domain : Set E))
    (hRS : UniformlyAgree R S) :
    UniformlyAgree (contract h0K R hR) (contract h0K S hS) := by
  obtain ⟨V,hKV,hVR,hVS,T,hV,hT,ht,he⟩ :=
    LashofFormalDiskNeighborhood.exists_convex_agreement hK hconv hRS
  exact agrees_on_convex_neighborhood h0K R S hR hS
    V hKV hVR hVS T hT ht he V hKV le_rfl hV

theorem germ_contract_eq_of_germ_eq
    (R S : FormalRepresentative (E := E) A E Q K)
    (hR : Convex ℝ (R.domain : Set E)) (hS : Convex ℝ (S.domain : Set E))
    (hRS : germ R = germ S) :
    germ (contract h0K R hR) = germ (contract h0K S hS) :=
  Quotient.sound (contract_agrees h0K hK hconv R S hR hS ((germ_eq_iff R S).mp hRS))

private theorem exists_convex_representative
    (F : FormalGerm (E := E) A E Q K) :
    ∃ R : FormalRepresentative (E := E) A E Q K,
      Convex ℝ (R.domain : Set E) ∧ germ R = F := by
  obtain ⟨R,_hRtop,hR,hRF⟩ := LashofFormalDiskNeighborhood.exists_convex_representative
    hK hconv F ⊤ (fun _ _ => mem_univ _)
  exact ⟨R,hR,hRF⟩

/-- A whole-time actual formal germ, independent of the chosen convex
representative; no parameter compactness is required. -/
def contractGerm (F : FormalGerm (E := E) A E Q K) :
    FormalGerm (E := E) (A × unitInterval) E Q K :=
  germ (contract h0K (Classical.choose (exists_convex_representative hK hconv F))
    (Classical.choose_spec (exists_convex_representative hK hconv F)).1)

theorem contractGerm_eq (F : FormalGerm (E := E) A E Q K)
    (R : FormalRepresentative (E := E) A E Q K)
    (hR : Convex ℝ (R.domain : Set E)) (hRF : germ R = F) :
    contractGerm h0K hK hconv F = germ (contract h0K R hR) :=
  germ_contract_eq_of_germ_eq h0K hK hconv _ R _ hR
    ((Classical.choose_spec (exists_convex_representative hK hconv F)).2.trans hRF.symm)

theorem contractGerm_germ (R : FormalRepresentative (E := E) A E Q K)
    (hR : Convex ℝ (R.domain : Set E)) :
    contractGerm h0K hK hconv (germ R) = germ (contract h0K R hR) :=
  contractGerm_eq h0K hK hconv (germ R) R hR rfl

@[simp] theorem contractGerm_zero (F : FormalGerm (E := E) A E Q K) :
    reparam (contractGerm h0K hK hconv F) (atTime 0) = F := by
  obtain ⟨R,hR,hRF⟩ := exists_convex_representative hK hconv F
  rw [contractGerm_eq h0K hK hconv F R hR hRF]
  exact (Quotient.sound (zero_agrees h0K R hR)).trans hRF

#print axioms contract_agrees
#print axioms contractGerm_eq
#print axioms contractGerm_zero
end LashofWholeDomainContraction
