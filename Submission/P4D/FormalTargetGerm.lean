import Submission.P4D.Port436
import Submission.P4D.FormalTargetRepresentative

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap

namespace LashofFormalTargetHomeomorph
open LashofFormalSpatialGerms
variable {E P P' M Q Q' : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace Q']
  [ChartedSpace E M] [ChartedSpace E Q] [ChartedSpace E Q'] {X K : Set M}

/-- Target transport commutes with the entire original parameter action. -/
theorem targetGerm_reparam (e : Q ≃ₜ Q') (F : FormalGerm (E := E) P M Q X)
    (a : C(P', P)) :
    targetGerm e (reparam F a) = reparam (targetGerm e F) a := by
  induction F using Quotient.inductionOn with
  | h F => rfl

/-- Spatial restriction changes neither actual representative nor target
transport, so the original restriction square commutes exactly. -/
theorem targetGerm_restrict (e : Q ≃ₜ Q') (hXK : X ⊆ K)
    (F : FormalGerm (E := E) P M Q K) :
    targetGerm e (restrict hXK F) = restrict hXK (targetGerm e F) := by
  induction F using Quotient.inductionOn with
  | h F => rfl

/-- The physical pair map cancels with its actual inverse on the same source. -/
theorem targetGerm_symm (e : Q ≃ₜ Q') (F : FormalGerm (E := E) P M Q X) :
    targetGerm e.symm (targetGerm e F) = F := by
  induction F using Quotient.inductionOn with
  | h F =>
    apply Quotient.sound
    refine ⟨F.domain,F.contains,le_rfl,le_rfl,F.map.source,
      F.map.open_source,F.map.section_mem_source,?_⟩
    intro z hz
    simp only [totalInclusion_id]
    refine ⟨hz,hz,?_⟩
    change e.symm.prodCongr e.symm (e.prodCongr e (F.map.toFun z)) = F.map.toFun z
    exact Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _)

theorem targetGerm_symm_apply (e : Q ≃ₜ Q') (F : FormalGerm (E := E) P M Q' X) :
    targetGerm e (targetGerm e.symm F) = F :=
  targetGerm_symm e.symm F

end LashofFormalTargetHomeomorph
#print axioms LashofFormalTargetHomeomorph.targetGerm_reparam
#print axioms LashofFormalTargetHomeomorph.targetGerm_restrict
#print axioms LashofFormalTargetHomeomorph.targetGerm_symm
#print axioms LashofFormalTargetHomeomorph.targetGerm_symm_apply
