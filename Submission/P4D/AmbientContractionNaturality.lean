import Submission.P4D.Port436
import Submission.P4D.AmbientContractionDescent

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Naturality of the actual point-germ contraction for arbitrary continuous
parameter maps. The equality is in the original whole-time spatial quotient. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofFormalSpatialGerms

namespace LashofAmbientFormalContraction

variable {E A B Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Q] [ChartedSpace E Q]

def parameterWithTime (q : C(B,A)) : C(B × unitInterval,A × unitInterval) :=
  ⟨fun z => (q z.1,z.2),(q.continuous.comp continuous_fst).prodMk continuous_snd⟩

theorem shiftedPoint_parameterTotal (U : TopologicalSpace.Opens E)
    (hU : Convex ℝ (U : Set E)) (h0 : (0 : E) ∈ U) (q : C(B,A))
    (z : FamilyTotal (E := E) (B × unitInterval) E U) :
    parameterTotal q U (shiftedPoint U hU h0 z) =
      shiftedPoint U hU h0 (parameterTotal (parameterWithTime q) U z) := by
  apply Subtype.ext
  rfl

theorem contract_reparam_agrees
    (R : FormalRepresentative (E := E) A E Q ({0} : Set E))
    (hR : Convex ℝ (R.domain : Set E)) (q : C(B,A)) :
    UniformlyAgree (contract (R.reparam q) hR)
      ((contract R hR).reparam (parameterWithTime q)) := by
  let L := contract (R.reparam q) hR
  let T := L.map.source
  refine ⟨R.domain,R.contains,le_rfl,le_rfl,T,L.map.open_source,
    L.map.section_mem_source,?_⟩
  intro z hz
  change totalInclusion (E := E) (le_refl R.domain) z ∈ L.map.source ∧
    totalInclusion (E := E) (le_refl R.domain) z ∈
      ((contract R hR).reparam (parameterWithTime q)).map.source ∧
    L.map.toFun (totalInclusion (E := E) (le_refl R.domain) z) =
      ((contract R hR).reparam (parameterWithTime q)).map.toFun
        (totalInclusion (E := E) (le_refl R.domain) z)
  rw [totalInclusion_id]
  refine ⟨hz,?_,?_⟩
  · have h : parameterTotal q R.domain
        (shiftedPoint R.domain hR (R.contains (mem_singleton 0)) z) ∈ R.map.source :=
      (contract_source_iff R.domain hR _ (R.reparam q).base (R.reparam q).map z).1 hz
    change parameterTotal (parameterWithTime q) R.domain z ∈ (contract R hR).map.source
    apply (contract_source_iff R.domain hR _ R.base R.map _).2
    exact (shiftedPoint_parameterTotal R.domain hR (R.contains (mem_singleton 0)) q z) ▸ h
  · exact congrArg R.map.toFun
      (shiftedPoint_parameterTotal R.domain hR (R.contains (mem_singleton 0)) q z)

/-- No parameter injectivity, compactness or separate choices are required. -/
theorem contractGerm_reparam
    (F : FormalGerm (E := E) A E Q ({0} : Set E)) (q : C(B,A)) :
    contractGerm (reparam F q) = reparam (contractGerm F) (parameterWithTime q) := by
  obtain ⟨_r,_hr,R,_hball,_hRtop,hR,hRF⟩ :=
    LashofFormalPointComparison.exists_ball_representative F ⊤ (mem_univ (0 : E))
  rw [← hRF,contractGerm_germ R hR]
  change contractGerm (germ (R.reparam q)) = germ ((contract R hR).reparam (parameterWithTime q))
  rw [contractGerm_germ (R.reparam q) hR]
  exact Quotient.sound (contract_reparam_agrees R hR q)

#print axioms contract_reparam_agrees
#print axioms contractGerm_reparam

end LashofAmbientFormalContraction
