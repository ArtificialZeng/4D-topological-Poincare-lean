import StageNegativeCornerTarget
import StageOffSeam
import ActualKinkyCornerCore

/-!
# CL-ACTUAL-STAGE-NEGATIVE-CORNER: proof

For every original `T`, `N`:
1. `rootMark_mem_offSeamSet`: the WHOLE root face (every parameter, rim included) lies in my OPEN off-seam patch of
   the root block (`StageOffSeam`, `4f238add9`). The other root-level vertex is excluded by `same_level`; a child block
   would need an explicit outgoing port equal to a corrected point (canonical `adjacent_block_equal_iff`, root's
   `explicit_ne_corrected`); blocks two levels away are excluded by `far_levels`.
2. `offSeam_difference_iff`: inside that patch, `retainedStageBoundary \ negativeFace` is EXACTLY the block's
   `boundarySet \ negativeFace`.
3. `mem_closure_iff_of_open_patch`: closure transported through the embedding restricted over an OPEN subset of its
   range. A closed embedding alone is not used as if it were open.
4. `block_rim_iff`: root's PROVED block corner `ActualKinkyBlockCorner.actualKinkyCornerTarget_holds`.

Hence the rim iff (`rootMark_mem_positiveBoundary_iff`) and the corner equality (`corner_eq`). Nothing about a
mapping-cylinder presentation is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageNegativeCornerProof
open Set Metric Topology Function GlobalSelfPlumbing DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary CoreFramedTubeBridge
open ActualFiniteStageOffSeam

/-- Closure transported through an embedding restricted over an OPEN subset of its range. -/
theorem mem_closure_iff_of_open_patch {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {E : X → Y}
    (hE : IsEmbedding E) {U : Set Y} (hU : IsOpen U) (hsub : U ⊆ range E) {S : Set Y} {A : Set X}
    (hSA : ∀ x, E x ∈ U → (E x ∈ S ↔ x ∈ A)) {x₀ : X} (hx₀ : E x₀ ∈ U) :
    E x₀ ∈ closure S ↔ x₀ ∈ closure A := by
  constructor
  · intro h
    rw [_root_.mem_closure_iff]
    intro W hW hxW
    obtain ⟨W',hW',rfl⟩ := hE.isInducing.isOpen_iff.mp hW
    obtain ⟨y,⟨hyW,hyU⟩,hyS⟩ := _root_.mem_closure_iff.mp h (W' ∩ U) (hW'.inter hU) ⟨hxW,hx₀⟩
    obtain ⟨x,rfl⟩ := hsub hyU
    exact ⟨x,hyW,(hSA x hyU).mp hyS⟩
  · intro h
    rw [_root_.mem_closure_iff]
    intro V hV hxV
    obtain ⟨x,⟨hxV',hxU⟩,hxA⟩ := _root_.mem_closure_iff.mp h (E ⁻¹' (V ∩ U))
      ((hV.inter hU).preimage hE.continuous) ⟨hxV,hx₀⟩
    exact ⟨E x,hxV',(hSA x hxU).mpr hxA⟩

variable (T : LevelTree) (N : ℕ)

/-- **The whole root face is off every seam**: no other original block meets the root block's corrected mark,
because an explicit outgoing port never equals a corrected point. -/
theorem rootMark_mem_offSeamSet (v : Vertex T 0) (a : FiniteKinkPorts.OuterTorus (T.kinkCount 0 v)) :
    stageBlock T N 0 (Nat.zero_le N) v (FiniteCorrectedOuterMark.correctedMark (T.sign 0 v) a) ∈
      offSeamSet T N 0 v := by
  intro hx
  obtain ⟨e,he⟩ := mem_iUnion.mp hx
  rcases e with ⟨e,heN⟩
  obtain ⟨w,hne,q,hq⟩ := mem_iUnion.mp he
  change stageBlock T N e (Nat.le_of_lt_succ heN) w q =
    stageBlock T N 0 (Nat.zero_le N) v (FiniteCorrectedOuterMark.correctedMark (T.sign 0 v) a) at hq
  rcases Nat.lt_or_ge e 2 with h2|h2
  · rcases Nat.lt_or_ge e 1 with h1|h1
    · obtain rfl : e = 0 := by omega
      have hwv := same_level T N hq
      subst hwv
      exact hne rfl
    · obtain rfl : e = 1 := by omega
      have hw := adjacent_level T N hq.symm
      subst hw
      have hn := nodeBlock_eq_of_stage T N hq.symm
      obtain ⟨b,hb,-⟩ := (InfiniteCorrected.adjacent_block_equal_iff T 0 w
        (FiniteCorrectedOuterMark.correctedMark (T.sign 0 (T.children 0 w).1) a) q).mp hn
      exact explicit_ne_corrected (T.sign 0 (T.children 0 w).1) (fun _ => T.kinkCount (0+1) w)
        (T.children 0 w).2 b a hb.symm
  · exact far_levels T N (by dsimp only; omega) _ q hq.symm

/-- The single-block rim iff, from root's PROVED block corner `actualKinkyCornerTarget_holds`. -/
theorem block_rim_iff {m : ℕ} (sign : Fin m → Bool) (a : FiniteKinkPorts.OuterTorus m) :
    FiniteCorrectedOuterMark.correctedMark sign a ∈ ActualReembeddingContract.positiveBoundary sign ↔
      ‖(a.2 : Plane)‖ = normalRadius := by
  have h := ActualKinkyBlockCorner.actualKinkyCornerTarget_holds m sign
  constructor
  · intro hp
    have hm : FiniteCorrectedOuterMark.correctedMark sign a ∈
        ActualReembeddingContract.positiveBoundary sign ∩ ActualReembeddingContract.negativeFace sign :=
      ⟨hp,a,rfl⟩
    rw [h] at hm
    obtain ⟨b,hb,he⟩ := hm
    obtain rfl := (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark sign).injective he
    exact hb
  · intro ha
    have hm : FiniteCorrectedOuterMark.correctedMark sign a ∈
        FiniteCorrectedOuterMark.correctedMark sign '' FiniteCorrectedOuterMark.torusBoundary m := ⟨a,ha,rfl⟩
    rw [← h] at hm
    exact hm.1

/-- Inside the root block's off-seam patch: the Stage positive-boundary difference set is EXACTLY the block one. -/
theorem offSeam_difference_iff (p : FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T)))
    (hp : stageBlock T N 0 (Nat.zero_le N) (rootVertex T) p ∈ offSeamSet T N 0 (rootVertex T)) :
    stageBlock T N 0 (Nat.zero_le N) (rootVertex T) p ∈
        retainedStageBoundary T N \ ActualFiniteStageMappingCylinder.negativeFace T N ↔
      p ∈ FiniteKinkBoundary.boundarySet (T.sign 0 (rootVertex T)) \
        ActualReembeddingContract.negativeFace (T.sign 0 (rootVertex T)) := by
  rw [mem_sdiff,mem_sdiff,offSeam_boundary_iff T N 0 (Nat.zero_le N) (rootVertex T) p hp]
  refine and_congr Iff.rfl (not_congr ?_)
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,(isClosedEmbedding_stageBlock T N 0 (Nat.zero_le N) (rootVertex T)).injective hb⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b,rfl⟩

/-- **The exact rim iff** for every original root attaching parameter. -/
theorem rootMark_mem_positiveBoundary_iff (a : FiniteKinkPorts.OuterTorus (T.kinkCount 0 (rootVertex T))) :
    stageRootMark T N a ∈ ActualFiniteStageMappingCylinder.positiveBoundary T N ↔
      ‖(a.2 : Plane)‖ = normalRadius := by
  have key := mem_closure_iff_of_open_patch
    (isClosedEmbedding_stageBlock T N 0 (Nat.zero_le N) (rootVertex T)).isEmbedding
    (isOpen_offSeamSet T N 0 (rootVertex T)) (offSeam_subset_range T N 0 (Nat.zero_le N) (rootVertex T))
    (S := retainedStageBoundary T N \ ActualFiniteStageMappingCylinder.negativeFace T N)
    (A := FiniteKinkBoundary.boundarySet (T.sign 0 (rootVertex T)) \
      ActualReembeddingContract.negativeFace (T.sign 0 (rootVertex T)))
    (offSeam_difference_iff T N) (rootMark_mem_offSeamSet T N (rootVertex T) a)
  exact key.trans (block_rim_iff (T.sign 0 (rootVertex T)) a)

/-- **The corner equality**: positive boundary ∩ negative face = the root mark's whole torus boundary. -/
theorem corner_eq :
    ActualFiniteStageMappingCylinder.positiveBoundary T N ∩ ActualFiniteStageMappingCylinder.negativeFace T N =
      stageRootMark T N '' FiniteCorrectedOuterMark.torusBoundary (T.kinkCount 0 (rootVertex T)) := by
  ext x
  constructor
  · rintro ⟨hx,a,rfl⟩
    exact ⟨a,(rootMark_mem_positiveBoundary_iff T N a).mp hx,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨(rootMark_mem_positiveBoundary_iff T N a).mpr ha,a,rfl⟩

end Poincare4D.ActualStageNegativeCornerProof

namespace Poincare4D.ActualStageNegativeCornerProof
open Poincare4D.ActualStageNegativeCornerNext

/-- **The frozen target.** -/
theorem stageNegativeCornerTarget_holds : stageNegativeCornerTarget :=
  fun T N => ⟨corner_eq T N,rootMark_mem_positiveBoundary_iff T N⟩

end Poincare4D.ActualStageNegativeCornerProof

#print axioms Poincare4D.ActualStageNegativeCornerProof.stageNegativeCornerTarget_holds
