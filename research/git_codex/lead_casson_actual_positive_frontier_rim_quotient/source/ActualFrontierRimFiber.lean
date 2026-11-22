import ActualRootRimObstruction
import ActualExplicitDefining

/-! The literal positive frontier is the quotient image of the closed
normal rim. Every actual collapsed branch has a representative there. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (FullHandle)
open CorrectedPresentation
open ActualStableStage (definingData region_eq)
open CassonDesignRealization.ArbitraryTree
open GlobalSelfPlumbing (normalRadius)

/-- The full original positive product rim, including its corner with the root mark. -/
def normalRim (T : LevelTree) : Set (FullHandle T) := {x | ‖(x.2 : ℂ)‖ = normalRadius}

theorem isClosed_normalRim (T : LevelTree) : IsClosed (normalRim T) :=
  isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const

theorem originalBranchFiber_meets_normalRim (T : LevelTree) (b : CassonGeometricControl.End T) :
    ((actualRegions T).branchFiber b ∩ normalRim T).Nonempty := by
  let S := actualRegions T
  let F (n : ℕ) := S.region n (b.val n) ∩ normalRim T
  have hc (n : ℕ) : IsCompact (F n) :=
    (S.compact n (b.val n)).inter_right (isClosed_normalRim T)
  have hn (d : ℕ) : (F (d+1)).Nonempty := by
    obtain ⟨x,_,hx,_,hr,_,_⟩ := actualRegion_exists_rimPair T d (b.val (d+1))
    exact ⟨x,hx,hr.2⟩
  have hstep (n : ℕ) : F (n+1) ⊆ F n := by
    have h := S.nested n (b.val (n+1))
    rw [b.property n] at h
    exact inter_subset_inter h subset_rfl
  have hnonempty (n : ℕ) : (F n).Nonempty := by
    cases n with
    | zero => exact (hn 0).mono (hstep 0)
    | succ d => exact hn d
  have hF : (⋂ n, F n).Nonempty := by
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    · exact hstep
    · exact hnonempty
    · exact hc 0
    · exact fun n => (hc n).isClosed
  obtain ⟨x,hx⟩ := hF
  exact ⟨x, mem_iInter.mpr (fun n => (mem_iInter.mp hx n).1), (mem_iInter.mp hx 0).2⟩

variable {T : LevelTree} (hT : NoTerminalVertices T)

theorem q_limitSet_subset_q_normalRim :
    (definingData T hT).q '' (definingData T hT).limitSet ⊆
      (definingData T hT).q '' normalRim T := by
  rintro _ ⟨x,hx,rfl⟩
  rw [definingData_limitSet_eq _ (region_eq hT), limitSet_eq] at hx
  obtain ⟨b,hxb,_⟩ := (actualRegions T).exists_unique_branch hx
  obtain ⟨y,hyb,hyr⟩ := originalBranchFiber_meets_normalRim T b
  refine ⟨y,hyr,Quot.sound (Or.inr fun n => ?_)⟩
  rw [region_eq hT]
  exact ⟨b.val (n+1),mem_iInter.mp hyb (n+1),mem_iInter.mp hxb (n+1)⟩

theorem positiveFrontier_eq_q_normalRim :
    (definingData T hT).positiveFrontier = (definingData T hT).q '' normalRim T := by
  change (definingData T hT).q '' (normalRim T ∪ (definingData T hT).limitSet) = _
  rw [image_union, union_eq_left.mpr (q_limitSet_subset_q_normalRim hT)]

end Poincare4D.ActualFrontier
