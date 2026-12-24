import Submission.P4D.Port436
import Submission.P4D.AmbientContractionNaturality
import Submission.P4D.NormalizedFormalExtension

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Ambient contraction over an entire prescribed spatial set.
The common convex neighborhood must contain that whole set, not only zero. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofFormalSpatialGerms
open LashofAmbientFormalContraction (shiftedPoint contractionMap atTime)
open LashofFormalDiskComparison (contractBaseMap)

namespace LashofWholeDomainContraction
variable {E A B Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Q] [ChartedSpace E Q]
  {K : Set E} (h0K : (0:E) ∈ K)

/-- The original ambient bundle map, with its full original spatial germ set. -/
def contract (R : FormalRepresentative (E := E) A E Q K)
    (hR : Convex ℝ (R.domain : Set E)) :
    FormalRepresentative (E := E) (A × unitInterval) E Q K :=
  ⟨R.domain,R.contains,
    R.base.comp (contractBaseMap R.domain hR (R.contains h0K)),
    R.map.comp (contractionMap R.domain hR (R.contains h0K))⟩

theorem source_iff (R : FormalRepresentative (E := E) A E Q K)
    (hR : Convex ℝ (R.domain : Set E))
    (z : FamilyTotal (E := E) (A × unitInterval) E R.domain) :
    z ∈ (contract h0K R hR).map.source ↔
      shiftedPoint R.domain hR (R.contains h0K) z ∈ R.map.source := by
  change z ∈ univ ∧ _ ↔ _
  exact and_iff_right (mem_univ _)

/-- Time zero agrees near the whole original K. -/
theorem zero_agrees (R : FormalRepresentative (E := E) A E Q K)
    (hR : Convex ℝ (R.domain : Set E)) :
    UniformlyAgree ((contract h0K R hR).reparam (atTime 0)) R := by
  refine ⟨R.domain,R.contains,le_rfl,le_rfl,R.map.source,
    R.map.open_source,R.map.section_mem_source,?_⟩
  intro z hz
  have he := LashofAmbientFormalContraction.contract_apply_zero
    R.domain hR (R.contains h0K) R.base R.map z
  have hs := LashofAmbientFormalContraction.contract_source_zero_iff
    R.domain hR (R.contains h0K) R.base R.map z
  exact ⟨hs.mpr hz,hz,he⟩

/-- A genuine common convex neighborhood lets original agreement survive
all times. The required neighborhood explicitly contains all of K. -/
theorem agrees_on_convex_neighborhood
    (R S : FormalRepresentative (E := E) A E Q K)
    (hR : Convex ℝ (R.domain : Set E)) (hS : Convex ℝ (S.domain : Set E))
    (W : TopologicalSpace.Opens E) (_hKW : K ⊆ W)
    (hWR : W ≤ R.domain) (hWS : W ≤ S.domain)
    (T : Set (FamilyTotal (E := E) A E W)) (hT : IsOpen T)
    (hsec : ∀ b, (FamilyBundle (E := E) A E W).sectionMap b ∈ T)
    (he : ∀ z ∈ T, totalInclusion (E := E) hWR z ∈ R.map.source ∧
      totalInclusion (E := E) hWS z ∈ S.map.source ∧
      R.map.toFun (totalInclusion (E := E) hWR z) =
        S.map.toFun (totalInclusion (E := E) hWS z))
    (V : TopologicalSpace.Opens E) (hKV : K ⊆ V) (hVW : V ≤ W)
    (hV : Convex ℝ (V : Set E)) :
    UniformlyAgree (contract h0K R hR) (contract h0K S hS) := by
  have h0V : (0:E) ∈ V := hKV h0K
  have hVR : V ≤ R.domain := hVW.trans hWR
  have hVS : V ≤ S.domain := hVW.trans hWS
  let J : C(FamilyTotal (E := E) (A × unitInterval) E V,
      FamilyTotal (E := E) A E W) :=
    (totalInclusion (E := E) hVW).comp (shiftedPoint V hV h0V)
  have hJsec (b : (A × unitInterval) × V) :
      J ((FamilyBundle (E := E) (A × unitInterval) E V).sectionMap b) ∈ T := by
    change totalInclusion (E := E) hVW (shiftedPoint V hV h0V _) ∈ T
    rw [LashofAmbientFormalContraction.shiftedPoint_section,totalInclusion_section]
    exact hsec _
  refine ⟨V,hKV,hVR,hVS,J ⁻¹' T,hT.preimage J.continuous,hJsec,?_⟩
  intro z hz
  have h := he (J z) hz
  have hJR : shiftedPoint R.domain hR (R.contains h0K)
      (totalInclusion (E := E) hVR z) = totalInclusion (E := E) hWR (J z) := by
    rw [LashofAmbientFormalContraction.shiftedPoint_totalInclusion
      R.domain V hVR hR hV _ h0V]
    exact (totalInclusion_comp hWR hVW (shiftedPoint V hV h0V z)).symm
  have hJS : shiftedPoint S.domain hS (S.contains h0K)
      (totalInclusion (E := E) hVS z) = totalInclusion (E := E) hWS (J z) := by
    rw [LashofAmbientFormalContraction.shiftedPoint_totalInclusion
      S.domain V hVS hS hV _ h0V]
    exact (totalInclusion_comp hWS hVW (shiftedPoint V hV h0V z)).symm
  refine ⟨(source_iff h0K R hR _).2 (hJR.symm ▸ h.1),
    (source_iff h0K S hS _).2 (hJS.symm ▸ h.2.1),?_⟩
  exact (congrArg R.map.toFun hJR).trans
    (h.2.2.trans (congrArg S.map.toFun hJS.symm))

#print axioms contract
#print axioms zero_agrees
#print axioms agrees_on_convex_neighborhood
end LashofWholeDomainContraction
