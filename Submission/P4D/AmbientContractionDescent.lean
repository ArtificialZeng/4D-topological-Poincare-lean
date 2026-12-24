import Submission.P4D.Port436
import Submission.P4D.AmbientFormalContraction
import Submission.P4D.ShrinkFormalDomain

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Ambient contraction respects the original uniform spatial germ relation.
The common agreement source is pulled back over a real convex ball, uniformly
for every parameter and every time. No compactness of the parameter is used. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofFormalSpatialGerms

namespace LashofAmbientFormalContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A Q : Type*} [TopologicalSpace A] [TopologicalSpace Q] [ChartedSpace E Q]

/-- Shrinking the base and translating the actual ambient pair commute. -/
theorem shiftedPoint_totalInclusion
    (U V : TopologicalSpace.Opens E) (hVU : V ≤ U)
    (hU : Convex ℝ (U : Set E)) (hV : Convex ℝ (V : Set E))
    (h0U : (0 : E) ∈ U) (h0V : (0 : E) ∈ V)
    (z : FamilyTotal (E := E) (A × unitInterval) E V) :
    shiftedPoint U hU h0U (totalInclusion (E := E) hVU z) =
      totalInclusion (E := E) hVU (shiftedPoint V hV h0V z) := rfl

/-- Agreement on one original spatial neighborhood survives the whole
actual ambient contraction, including its source memberships. -/
theorem contract_agrees
    (R S : FormalRepresentative (E := E) A E Q ({0} : Set E))
    (hR : Convex ℝ (R.domain : Set E)) (hS : Convex ℝ (S.domain : Set E))
    (hRS : UniformlyAgree R S) :
    UniformlyAgree (contract R hR) (contract S hS) := by
  obtain ⟨W,hXW,hWR,hWS,T,hT,hsec,he⟩ := hRS
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp W.isOpen 0 (hXW (mem_singleton 0))
  let V : TopologicalSpace.Opens E := ⟨Metric.ball 0 r,Metric.isOpen_ball⟩
  have hVW : V ≤ W := hball
  have h0V : (0 : E) ∈ V := Metric.mem_ball_self hr
  have hXV : ({0} : Set E) ⊆ V := by rintro x rfl; exact h0V
  have hV : Convex ℝ (V : Set E) := convex_ball 0 r
  have hVR : V ≤ R.domain := hVW.trans hWR
  have hVS : V ≤ S.domain := hVW.trans hWS
  let J : C(FamilyTotal (E := E) (A × unitInterval) E V,
      FamilyTotal (E := E) A E W) :=
    (totalInclusion (E := E) hVW).comp (shiftedPoint V hV h0V)
  have hJsec (b : (A × unitInterval) × V) :
      J ((FamilyBundle (E := E) (A × unitInterval) E V).sectionMap b) ∈ T := by
    change totalInclusion (E := E) hVW (shiftedPoint V hV h0V _) ∈ T
    rw [shiftedPoint_section,totalInclusion_section]
    exact hsec _
  refine ⟨V,hXV,hVR,hVS,J ⁻¹' T,hT.preimage J.continuous,hJsec,?_⟩
  intro z hz
  have h := he (J z) hz
  have hJR : shiftedPoint R.domain hR (R.contains (mem_singleton 0))
      (totalInclusion (E := E) hVR z) = totalInclusion (E := E) hWR (J z) := by
    rw [shiftedPoint_totalInclusion R.domain V hVR hR hV _ h0V]
    exact (totalInclusion_comp hWR hVW (shiftedPoint V hV h0V z)).symm
  have hJS : shiftedPoint S.domain hS (S.contains (mem_singleton 0))
      (totalInclusion (E := E) hVS z) = totalInclusion (E := E) hWS (J z) := by
    rw [shiftedPoint_totalInclusion S.domain V hVS hS hV _ h0V]
    exact (totalInclusion_comp hWS hVW (shiftedPoint V hV h0V z)).symm
  constructor
  · exact (contract_source_iff R.domain hR _ R.base R.map _).2 (hJR.symm ▸ h.1)
  constructor
  · exact (contract_source_iff S.domain hS _ S.base S.map _).2 (hJS.symm ▸ h.2.1)
  · exact (congrArg R.map.toFun hJR).trans
      (h.2.2.trans (congrArg S.map.toFun hJS.symm))

/-- Any two convex representatives of the same original germ give the same
whole time-parameter germ after contraction. -/
theorem germ_contract_eq_of_germ_eq
    (R S : FormalRepresentative (E := E) A E Q ({0} : Set E))
    (hR : Convex ℝ (R.domain : Set E)) (hS : Convex ℝ (S.domain : Set E))
    (hRS : germ R = germ S) :
    germ (contract R hR) = germ (contract S hS) :=
  Quotient.sound (contract_agrees R S hR hS ((germ_eq_iff R S).mp hRS))

private theorem exists_convex_representative
    (F : FormalGerm (E := E) A E Q ({0} : Set E)) :
    ∃ R : FormalRepresentative (E := E) A E Q ({0} : Set E),
      Convex ℝ (R.domain : Set E) ∧ germ R = F := by
  obtain ⟨_r,_hr,R,_hball,_hRtop,hR,hRF⟩ :=
    LashofFormalPointComparison.exists_ball_representative F ⊤ (mem_univ (0 : E))
  exact ⟨R,hR,hRF⟩

/-- The actual contraction on the existing point-germ carrier. Its value is
independent of the auxiliary convex representative, as `contractGerm_eq` shows. -/
def contractGerm (F : FormalGerm (E := E) A E Q ({0} : Set E)) :
    FormalGerm (E := E) (A × unitInterval) E Q ({0} : Set E) :=
  germ (contract (Classical.choose (exists_convex_representative F))
    (Classical.choose_spec (exists_convex_representative F)).1)

theorem contractGerm_eq
    (F : FormalGerm (E := E) A E Q ({0} : Set E))
    (R : FormalRepresentative (E := E) A E Q ({0} : Set E))
    (hR : Convex ℝ (R.domain : Set E)) (hRF : germ R = F) :
    contractGerm F = germ (contract R hR) :=
  germ_contract_eq_of_germ_eq _ R _ hR
    ((Classical.choose_spec (exists_convex_representative F)).2.trans hRF.symm)

theorem contractGerm_germ
    (R : FormalRepresentative (E := E) A E Q ({0} : Set E))
    (hR : Convex ℝ (R.domain : Set E)) :
    contractGerm (germ R) = germ (contract R hR) :=
  contractGerm_eq (germ R) R hR rfl

@[simp] theorem contractGerm_zero
    (F : FormalGerm (E := E) A E Q ({0} : Set E)) :
    reparam (contractGerm F) (atTime 0) = F := by
  obtain ⟨R,hR,hRF⟩ := exists_convex_representative F
  rw [contractGerm_eq F R hR hRF]
  exact (Quotient.sound (contract_zero_agrees_original R hR)).trans hRF

end LashofAmbientFormalContraction

#print axioms LashofAmbientFormalContraction.contract_agrees
#print axioms LashofAmbientFormalContraction.germ_contract_eq_of_germ_eq
#print axioms LashofAmbientFormalContraction.contractGerm_eq
#print axioms LashofAmbientFormalContraction.contractGerm_zero
