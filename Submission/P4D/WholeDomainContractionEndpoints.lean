import Submission.P4D.Port436
import Submission.P4D.WholeDomainContraction
import Submission.P4D.NormalizedFormalExtension

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Two actual representative-level interfaces for whole-domain contraction:
arbitrary parameter naturality and its true normalized endpoint near ALL K. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms
open LashofAmbientFormalContraction (shiftedPoint parameterWithTime atTime)
open LashofWholeDomainContraction (contract source_iff)

namespace LashofWholeDomainContractionEndpoints

variable {E A B Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Q] [ChartedSpace E Q]
  {K : Set E} (h0K : (0:E) ∈ K)

omit [NormedSpace ℝ E] in
theorem origin_subset (h0 : (0:E) ∈ K) : ({0} : Set E) ⊆ K := by
  rintro x rfl
  exact h0

/-- Naturality holds on the original entire K-domain and a real open
whole-section source, for every continuous parameter map without compactness. -/
theorem contract_reparam_agrees
    (R : FormalRepresentative (E := E) A E Q K)
    (hR : Convex ℝ (R.domain : Set E)) (q : C(B,A)) :
    UniformlyAgree (contract h0K (R.reparam q) hR)
      ((contract h0K R hR).reparam (parameterWithTime q)) := by
  let L := contract h0K (R.reparam q) hR
  refine ⟨R.domain,R.contains,le_rfl,le_rfl,L.map.source,
    L.map.open_source,L.map.section_mem_source,?_⟩
  intro z hz
  change totalInclusion (E := E) (le_refl R.domain) z ∈ L.map.source ∧
    totalInclusion (E := E) (le_refl R.domain) z ∈
      ((contract h0K R hR).reparam (parameterWithTime q)).map.source ∧
    L.map.toFun (totalInclusion (E := E) (le_refl R.domain) z) =
      ((contract h0K R hR).reparam (parameterWithTime q)).map.toFun
        (totalInclusion (E := E) (le_refl R.domain) z)
  rw [totalInclusion_id]
  refine ⟨hz,?_,?_⟩
  · have h : parameterTotal q R.domain
        (shiftedPoint R.domain hR (R.contains h0K) z) ∈ R.map.source :=
      (source_iff h0K (R.reparam q) hR z).1 hz
    change parameterTotal (parameterWithTime q) R.domain z ∈ (contract h0K R hR).map.source
    apply (source_iff h0K R hR _).2
    exact (LashofAmbientFormalContraction.shiftedPoint_parameterTotal
      R.domain hR (R.contains h0K) q z) ▸ h
  · exact congrArg R.map.toFun (LashofAmbientFormalContraction.shiftedPoint_parameterTotal
      R.domain hR (R.contains h0K) q z)

/-- Time one agrees with the TRUE normalized extension of the original zero
restriction, near the WHOLE K. Only representative-level restriction is used. -/
theorem one_agrees_extension
    (R : FormalRepresentative (E := E) A E Q K)
    (hR : Convex ℝ (R.domain : Set E)) :
    UniformlyAgree ((contract h0K R hR).reparam (atTime 1))
      (LashofNormalizedFormalExtension.extensionRepresentative K
        (restrictRepresentative (origin_subset h0K) R)) := by
  let C := (contract h0K R hR).reparam (atTime 1)
  let F := LashofNormalizedFormalExtension.extensionRepresentative K
    (restrictRepresentative (origin_subset h0K) R)
  let J := totalInclusion (E := E) (P := A) (le_top : R.domain ≤ ⊤)
  let S : Set (FamilyTotal (E := E) A E R.domain) := C.map.source ∩ J ⁻¹' F.map.source
  have hS : IsOpen S := C.map.open_source.inter (F.map.open_source.preimage J.continuous)
  have hs (b : A × R.domain) : (FamilyBundle (E := E) A E R.domain).sectionMap b ∈ S := by
    constructor
    · exact C.map.section_mem_source b
    · change totalInclusion (E := E) (le_top : R.domain ≤ ⊤) _ ∈ F.map.source
      rw [totalInclusion_section]
      exact F.map.section_mem_source _
  refine ⟨R.domain,R.contains,le_rfl,le_top,S,hS,hs,?_⟩
  intro z hz
  have hp : LashofNormalizedFormalExtension.zeroTotal R.domain (R.contains h0K) (J z) =
      shiftedPoint R.domain hR (R.contains h0K)
        (parameterTotal (atTime 1) R.domain z) := by
    rw [LashofAmbientFormalContraction.parameterTotal_atTime,
      LashofAmbientFormalContraction.shiftedPoint_one]
    apply Subtype.ext
    rfl
  change z ∈ C.map.source ∧ J z ∈ F.map.source ∧
    R.map.toFun (shiftedPoint R.domain hR (R.contains h0K)
      (parameterTotal (atTime 1) R.domain z)) =
    R.map.toFun (LashofNormalizedFormalExtension.zeroTotal R.domain (R.contains h0K) (J z))
  exact ⟨hz.1,hz.2,congrArg R.map.toFun hp.symm⟩

#print axioms contract_reparam_agrees
#print axioms one_agrees_extension

end LashofWholeDomainContractionEndpoints
