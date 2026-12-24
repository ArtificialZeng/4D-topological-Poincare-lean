import Submission.P4D.Port436
import Submission.P4D.NormalizedFormalExtension
import Submission.P4D.SimplicialContraction
import Submission.P4D.ShrinkFormalDomain

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Restriction of the actual normalized extension is the SAME previously
constructed point normalizer, with its original ambient tangent pairs. -/
noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms LashofAmbientFormalContraction

namespace LashofNormalizedFormalExtension

variable {E P Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [TopologicalSpace Q] [ChartedSpace E Q]

/-- The original convex representative contraction and the whole-space
extension agree at time one on a genuine whole-section open source. -/
theorem extension_agrees_contraction_endpoint
    (R : FormalRepresentative (E := E) P E Q ({0} : Set E))
    (hR : Convex ℝ (R.domain : Set E)) :
    UniformlyAgree (extensionRepresentative ({0} : Set E) R)
      ((contract R hR).reparam (atTime 1)) := by
  let F := extensionRepresentative ({0} : Set E) R
  let G := (contract R hR).reparam (atTime 1)
  let J := totalInclusion (E := E) (P := P) (le_top : R.domain ≤ ⊤)
  let S : Set (FamilyTotal (E := E) P E R.domain) := J ⁻¹' F.map.source ∩ G.map.source
  have hS : IsOpen S := (F.map.open_source.preimage J.continuous).inter G.map.open_source
  have hs (b : P × R.domain) : (FamilyBundle (E := E) P E R.domain).sectionMap b ∈ S := by
    constructor
    · change totalInclusion (E := E) (le_top : R.domain ≤ ⊤) _ ∈ F.map.source
      rw [totalInclusion_section]
      exact F.map.section_mem_source _
    · exact G.map.section_mem_source b
  refine ⟨R.domain,R.contains,le_top,le_rfl,S,hS,hs,?_⟩
  intro z hz
  have hp : zeroTotal R.domain (R.contains (mem_singleton 0)) (J z) =
      shiftedPoint R.domain hR (R.contains (mem_singleton 0))
        (parameterTotal (atTime 1) R.domain z) := by
    rw [parameterTotal_atTime,shiftedPoint_one]
    apply Subtype.ext
    rfl
  change J z ∈ F.map.source ∧ z ∈ G.map.source ∧
    R.map.toFun (zeroTotal R.domain (R.contains (mem_singleton 0)) (J z)) =
      R.map.toFun (shiftedPoint R.domain hR (R.contains (mem_singleton 0))
        (parameterTotal (atTime 1) R.domain z))
  exact ⟨hz.1,hz.2,congrArg R.map.toFun hp⟩

/-- This is the existing canonical normalizer on the original point germ,
not a newly selected or pointwise-defined replacement. -/
theorem extension_point_eq_normalized
    (F : FormalGerm (E := E) P E Q ({0} : Set E)) :
    extension ({0} : Set E) F = LashofPointSimplicialContraction.normalizedGerm F := by
  obtain ⟨_r,_hr,R,_hball,_hRtop,hR,hRF⟩ :=
    LashofFormalPointComparison.exists_ball_representative F ⊤ (mem_univ (0:E))
  unfold LashofPointSimplicialContraction.normalizedGerm
  rw [← hRF,contractGerm_germ R hR]
  exact Quotient.sound (extension_agrees_contraction_endpoint R hR)

theorem restrict_extension_eq_normalized {K : Set E} (h0K : ({0} : Set E) ⊆ K)
    (F : FormalGerm (E := E) P E Q ({0} : Set E)) :
    restrict h0K (extension K F) = LashofPointSimplicialContraction.normalizedGerm F := by
  rw [restrict_extension]
  exact extension_point_eq_normalized F

/-- The point-side composite for spatial restriction to zero is precisely
the already constructed actual simplicial normalizer. -/
theorem extension_restriction (K : Set E) (h0K : ({0} : Set E) ⊆ K) :
    extensionMap (Q := Q) K ≫ LashofFormalGermSSet.restriction (E := E) (Q := Q) h0K =
      LashofPointSimplicialContraction.normalizer (E := E) (Q := Q) := by
  ext n F
  exact restrict_extension_eq_normalized h0K F

#print axioms extension_agrees_contraction_endpoint
#print axioms extension_point_eq_normalized
#print axioms extension_restriction

end LashofNormalizedFormalExtension
