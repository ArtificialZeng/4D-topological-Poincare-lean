import NormalProductBoundaryTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNormalProductBoundary
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary
open ActualFiniteStageMappingCylinder ActualFiniteStageRays ActualStageBoundaryLayers
open ActualPositiveStageCollar ActualTerminalAnnularShadows ActualTerminalNormalProducts

variable (T : LevelTree) (N : ℕ)

theorem retained_eq_positive_union_negative :
    retainedStageBoundary T N = positiveBoundary T N ∪ negativeFace T N := by
  ext x
  constructor
  · intro hx
    by_cases hn : x ∈ negativeFace T N
    · exact Or.inr hn
    · exact Or.inl (subset_closure ⟨hx,hn⟩)
  · rintro (hx | hx)
    · exact (closure_minimal sdiff_subset (isClosed_retainedStageBoundary T N)) hx
    · rcases hx with ⟨a,rfl⟩
      exact root_whole_mark_mem T N (rootVertex T) a

theorem ray_positive_iff (a : PositiveBoundary T N) (t : I) (ht : t ≠ 0) :
    actualRay T N (a,t) ∈ positiveBoundary T N ↔ t = 1 := by
  constructor
  · intro hx
    let b : PositiveBoundary T N := ⟨actualRay T N (a,t),hx⟩
    have he : actualRay T N (a,t) = actualRay T N (b,1) := by
      rw [actualRay_one]
    exact congrArg Prod.snd (positive_injective T N ht (by norm_num) he)
  · rintro rfl
    rw [actualRay_one]
    exact a.property

theorem ray_retained_iff (a : PositiveBoundary T N) (t : I) (ht : t ≠ 0) :
    actualRay T N (a,t) ∈ retainedStageBoundary T N ↔ t = 1 ∨ a ∈ edge T N := by
  rw [retained_eq_positive_union_negative, mem_union, ray_positive_iff T N a t ht,
    ray_negative_iff T N a t ht]

theorem originalProduct_retained_iff (i : TerminalPort T N)
    (p : (loopCircle × NormalDisk T N i) × PositiveTime) :
    originalProduct T N i p ∈ retainedStageBoundary T N ↔ p.2.val = 1 := by
  change actualRay T N ((originalProducts T N).tube i p.1,p.2.val) ∈ _ ↔ _
  rw [ray_retained_iff T N _ p.2.val p.2.property]
  constructor
  · rintro (h | h)
    · exact h
    · have hn := (originalProducts T N).avoids_negative i p
      exact False.elim (hn ((ray_negative_iff T N _ p.2.val p.2.property).mpr h))
  · exact Or.inl

theorem normalProductBoundaryTarget_holds : normalProductBoundaryTarget := by
  intro T N
  exact ⟨ray_positive_iff T N,ray_retained_iff T N,originalProduct_retained_iff T N⟩

end Poincare4D.ActualNormalProductBoundary
#print axioms Poincare4D.ActualNormalProductBoundary.normalProductBoundaryTarget_holds
