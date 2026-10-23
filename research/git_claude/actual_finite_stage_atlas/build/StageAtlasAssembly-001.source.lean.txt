import StageOffSeam
import CorrectedFiniteAtlas
import FiniteStageAtlasTarget

/-!
# CL-ACTUAL-FINITE-STAGE-ATLAS: the assembly, conditional on EXACTLY root's frozen star target

- `star_chart`: at a point of root's `starOpenSet T N d v`, my corrected finite atlas on the literal star
  `CorrectedNext (T.sign d v) (childCounts T d v) (childSigns T d v)` (`23a1f4c23`) is transported through the
  input's open restriction of `E`. Compatibility comes from the input's whole-source retained-boundary law.
- `exists_compatible_chart`: the full cover. Off every seam, the block chart from `StageOffSeam`; on a seam, the
  parent's star chart.
- `finiteStageAssemblyTarget_holds`: the frozen interim conditional statement. It is NOT final acceptance; the final
  theorem is in `FiniteStageAtlas`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageAtlasAssembly
open Set Metric Topology Function GlobalSelfPlumbing DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary CoreFramedTubeBridge
open HalfSpaceBoundaryRestriction ActualAttachmentAtlas
open ActualFiniteStageOffSeam

variable (T : LevelTree) (N : ℕ)

/-- **Star chart.** My corrected finite atlas on the literal star `CorrectedNext`, transported through the star
input's open restriction. Compatibility uses the input's whole-source retained-boundary law. -/
theorem star_chart (hstar : ActualStageStarNeighborhood.starNeighborhoodTarget) (d : ℕ) (hd : d+1 ≤ N)
    (v : Vertex T d) (x : Stage T N) (hx : x ∈ ActualStageStarNeighborhood.starOpenSet T N d v) :
    ∃ e : OpenPartialHomeomorph (Stage T N) (EuclideanHalfSpace 4),
      x ∈ e.source ∧ Compatible e (retainedStageBoundary T N) := by
  obtain ⟨E,hE,-,-,hopen,hsub,hemb,-,hbd⟩ := hstar T N d hd v
  obtain ⟨y,rfl⟩ := hsub hx
  let : Nonempty (E ⁻¹' ActualStageStarNeighborhood.starOpenSet T N d v) := ⟨⟨y,hx⟩⟩
  have hs := (hopen.preimage E.continuous).isOpenEmbedding_subtypeVal
  obtain ⟨e,he,hcomp⟩ := ActualCorrectedFiniteAtlasProof.correctedFiniteAtlasTarget_holds _
    (T.sign d v) (childCounts T d v) (ActualStageStarNeighborhood.childSigns T d v) y
  refine ⟨transportChart Subtype.val hs _ hemb e,transportChart_mem Subtype.val hs _ hemb e ⟨y,hx⟩ he,?_⟩
  apply ActualAttachmentBoundary.transportChart_compatible
  exact fun z hz => (hcomp z.val hz).trans (hbd z.val z.2).symm

/-- **Full cover.** Every point is off all seams in its block, or on a parent/child seam inside the parent's star
open set. -/
theorem exists_compatible_chart (hstar : ActualStageStarNeighborhood.starNeighborhoodTarget) (x : Stage T N) :
    ∃ e : OpenPartialHomeomorph (Stage T N) (EuclideanHalfSpace 4),
      x ∈ e.source ∧ Compatible e (retainedStageBoundary T N) := by
  obtain ⟨d,hd,v,p,rfl⟩ := exists_block T N x
  by_cases hoff : stageBlock T N d hd v p ∈ offSeamSet T N d v
  · exact offSeam_chart T N d hd v p hoff
  · have hx : stageBlock T N d hd v p ∈ otherBlocks T N d v := not_not.mp hoff
    obtain ⟨e,he⟩ := mem_iUnion.mp hx
    rcases e with ⟨e,heN⟩
    obtain ⟨w,hne,q,hq⟩ := mem_iUnion.mp he
    change stageBlock T N e (Nat.le_of_lt_succ heN) w q = stageBlock T N d hd v p at hq
    rcases lt_trichotomy e d with hlt|heq|hgt
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with h1|h1
      · subst h1
        have hw := adjacent_level T N hq
        have hm := seam_mem_starOpenSet T N (Nat.le_of_lt_succ heN) hd hw q p hq
        rw [hq] at hm
        exact star_chart T N hstar e hd w _ hm
      · exact absurd hq (far_levels T N (by dsimp only; omega) q p)
    · subst heq
      have hwv := same_level T N hq
      subst hwv
      exact absurd rfl hne
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with h1|h1
      · subst h1
        have hw := adjacent_level T N hq.symm
        exact star_chart T N hstar d (Nat.le_of_lt_succ heN) v _
          (seam_mem_starOpenSet T N hd (Nat.le_of_lt_succ heN) hw p q hq.symm)
      · exact absurd hq.symm (far_levels T N (by dsimp only; omega) p q)

end Poincare4D.ActualFiniteStageAtlasAssembly

namespace Poincare4D.ActualFiniteStageAtlasAssembly
open Poincare4D.ActualFiniteStageAtlasNext

/-- **Interim CONDITIONAL assembly** (the frozen `finiteStageAssemblyTarget`): its only input is EXACTLY root's frozen
`starNeighborhoodTarget`. -/
theorem finiteStageAssemblyTarget_holds : finiteStageAssemblyTarget :=
  fun hstar T N x => exists_compatible_chart T N hstar x

end Poincare4D.ActualFiniteStageAtlasAssembly

#print axioms Poincare4D.ActualFiniteStageAtlasAssembly.finiteStageAssemblyTarget_holds
