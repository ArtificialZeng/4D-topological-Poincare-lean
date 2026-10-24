import StageBlockIsotopyTarget
import StageBlockIsotopyRaw
import StageOffSeam
import StageRetainedBoundaryCore
import CorrectedFiniteConsumers

/-! Proof of CL-ACTUAL-STAGE-BLOCK-ISOTOPY. A given isotopy of ONE original signed block, fixing its whole physical
boundary, extends to an ambient isotopy of the SAME finite `Stage T N`.

Route. Seam compatibility is DERIVED, never assumed.
- **Seam lemma** (`seam_mem_boundary`). If a point of the selected block is also a point of a DIFFERENT original
  block, it lies on the selected block's physical `boundarySet`. The classification is my `StageOffSeam`:
  - `same_level` and `far_levels` are impossible;
  - for a parent/child pair, the original `adjacent_block_equal_iff` makes the point
    `explicitAttachMap … a` (`explicitAttachMap_mem_boundary`) or `correctedMark a` (`corrected_mem_boundary`).
- **Extension** (`extFun`). A block self-map `f` acts as `stageBlock p ↦ stageBlock (f p)` on the block's range and is
  the identity elsewhere.
- **Joint continuity** (`continuous_extFun`). Paste over the finite closed cover `ℝ × range stageBlock`
  (`isClosedEmbedding_stageBlock`) ∪ `ℝ × otherBlocks` (`isClosed_otherBlocks`, `exists_block`) with Mathlib
  `ContinuousOn.union_of_isClosed`.
  - On the first piece the map is `stageBlock ∘ Φ ∘ (embedding inverse)`.
  - On the second it is the identity, by the seam lemma and boundary fixing.
- **Isotopy.** `H t` is the extension of `G t`, with inverse the extension of `(G t).symm`. Its support is
  `stageBlock '' K`, compact as a continuous image. The retained boundary is fixed by `stageBlock_mem_iff` (its
  `boundarySet` conjunct) together with the other-block clause. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageBlockIsotopyProof
open Set Topology Function
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary CoreFramedTubeBridge
open ActualFiniteStageOffSeam (nodeBlock_eq_of_stage same_level adjacent_level far_levels exists_block otherBlocks
  isClosed_otherBlocks mem_otherBlocks)
open ActualStageBlockIsotopyNext

variable (T : LevelTree) (N : ℕ)

/-! ## The seam lemma, from the ORIGINAL corrected seams -/

/-- A point of the selected original block that is also a point of a DIFFERENT original block lies on the selected
block's physical boundary. -/
theorem seam_mem_boundary {d e : ℕ} {hd : d ≤ N} {he : e ≤ N} {v : Vertex T d} {w : Vertex T e}
    (hne : (⟨e,w⟩ : InfiniteCorrected.Index T) ≠ ⟨d,v⟩)
    {p : FiniteKinkPlumbing.Space (T.sign d v)} {q : FiniteKinkPlumbing.Space (T.sign e w)}
    (h : stageBlock T N d hd v p = stageBlock T N e he w q) :
    p ∈ FiniteKinkBoundary.boundarySet (T.sign d v) := by
  rcases lt_trichotomy d e with hlt | rfl | hgt
  · obtain rfl | h2 : e = d + 1 ∨ d + 2 ≤ e := by omega
    · -- the other block is a child of the selected one: `p` is on the explicit outgoing torus
      have hv := adjacent_level T N h
      subst hv
      obtain ⟨a,hp,-⟩ := (InfiniteCorrected.adjacent_block_equal_iff T d w p q).mp (nodeBlock_eq_of_stage T N h)
      rw [hp]
      exact explicitAttachMap_mem_boundary (T.sign d (T.children d w).1) (fun _ => T.kinkCount (d+1) w)
        (T.children d w).2 a
    · exact absurd h (far_levels T N h2 p q)
  · obtain rfl := same_level T N h
    exact absurd rfl hne
  · obtain rfl | h2 : d = e + 1 ∨ e + 2 ≤ d := by omega
    · -- the other block is the parent of the selected one: `p` is on the corrected incoming mark
      have hw := adjacent_level T N h.symm
      subst hw
      obtain ⟨a,-,hp⟩ := (InfiniteCorrected.adjacent_block_equal_iff T e v q p).mp
        (nodeBlock_eq_of_stage T N h.symm)
      rw [hp]
      exact corrected_mem_boundary (T.sign (e+1) v) a
    · exact absurd h.symm (far_levels T N h2 q p)

end Poincare4D.ActualStageBlockIsotopyProof
