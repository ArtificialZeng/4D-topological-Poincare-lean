import StagePositiveBlockCoverTarget
import StagePositiveSuccessor
import MultiportAnnular

/-!
# CL-ACTUAL-STAGE-POSITIVE-BLOCK-COVER: proof

For every original `T`, `N`, `d ≤ N` and `v`:
- `parentMark_open_iff`: the explicit attaching map's open-trace image is EXACTLY `⋃ k, tube k '' {‖w‖ < r_k}`, with
  every boundary parameter kept (via `torusCoordinates`, `norm_torusCoordinates_snd`). So root's `keptParent` is the
  boundary minus all open explicit tubes (`keptParent_iff`).
- `mem_cut_iff`: the literal `cut` is the block positive boundary minus the same open tubes. With my `blockPositive_eq`
  (`277c1cada`), `mem_localPiece_iff` puts both pieces in one formula.
- Clause 1 (`preimage_eq`): my `positiveBoundary_eq` (retained boundary minus the open root interior) and root's
  `stageBlock_mem_iff` (`keptBlock`).
  - The root block uses `rootVertex_unique` and injectivity of `stageBlock`.
  - Any other block never meets the open root face (`rootOpen_not_mem`, my open off-seam root patch).
- Clause 2 (`cover`): every Stage point is a block point (`exists_block`).
- Clause 3: `cut` is closed in the closed `PositiveBoundary` (my `isClosed_cut`, admissible radii from
  `admissible_radii`), and the block is compact. The closed restricted embeddings come from my
  `isClosedEmbedding_mapsTo_restrict`.

No Stage MC, ray, atlas, covering or range input.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStagePositiveBlockCoverProof
open Set Metric Topology Function GlobalSelfPlumbing DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary CoreFramedTubeBridge
open ActualFiniteStageMappingCylinder

section Block
variable {m : ℕ} (sign : Fin m → Bool)

theorem norm_torusCoordinates_snd (c : ℕ) (r : ℝ) (hr : 0 < r) (a : FiniteKinkPorts.OuterTorus c) :
    ‖((FiniteOuterCoordinates.torusCoordinates c r hr a).2 : Plane)‖ = (r / normalRadius) * ‖(a.2 : Plane)‖ := by
  change ‖(r / normalRadius) • (a.2 : Plane)‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr (by norm_num))]

/-- **Open-port identification, every parameter kept**: the explicit attaching map's open-trace image is exactly the
union of the explicit tubes' open normal interiors. -/
theorem parentMark_open_iff (count : Fin m → ℕ) (p : FiniteKinkPlumbing.Space sign) :
    p ∈ FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count) ''
        ActualCorrectedAttachmentBoundary.traceInterior count ↔
      ∃ (k : Fin m) (q : ExplicitFiniteGeneratorTubes.SolidTorus sign k),
        ‖(q.2 : Plane)‖ < ExplicitFiniteGeneratorTubes.radius sign k ∧ ExplicitFiniteGeneratorTubes.tube sign k q = p := by
  have hN : (0:ℝ) < normalRadius := by norm_num
  constructor
  · rintro ⟨⟨k,a⟩,ha,rfl⟩
    refine ⟨k,FiniteOuterCoordinates.torusCoordinates (count k) (ExplicitFiniteGeneratorTubes.radius sign k)
      (ExplicitFiniteGeneratorTubes.radius_pos sign k) a,?_,rfl⟩
    rw [norm_torusCoordinates_snd]
    have ha' : ‖(a.2 : Plane)‖ < normalRadius := ha
    have hr := ExplicitFiniteGeneratorTubes.radius_pos sign k
    calc ExplicitFiniteGeneratorTubes.radius sign k / normalRadius * ‖(a.2 : Plane)‖
        < ExplicitFiniteGeneratorTubes.radius sign k / normalRadius * normalRadius :=
          mul_lt_mul_of_pos_left ha' (div_pos hr hN)
      _ = ExplicitFiniteGeneratorTubes.radius sign k := div_mul_cancel₀ _ hN.ne'
  · rintro ⟨k,q,hq,rfl⟩
    let e := FiniteOuterCoordinates.torusCoordinates (count k) (ExplicitFiniteGeneratorTubes.radius sign k)
      (ExplicitFiniteGeneratorTubes.radius_pos sign k)
    refine ⟨⟨k,e.symm q⟩,?_,?_⟩
    · have hn := norm_torusCoordinates_snd (count k) (ExplicitFiniteGeneratorTubes.radius sign k)
        (ExplicitFiniteGeneratorTubes.radius_pos sign k) (e.symm q)
      rw [e.apply_symm_apply] at hn
      have hr := ExplicitFiniteGeneratorTubes.radius_pos sign k
      change ‖((e.symm q).2 : Plane)‖ < normalRadius
      by_contra hge'
      have hge : normalRadius ≤ ‖((e.symm q).2 : Plane)‖ := le_of_not_gt hge'
      have : ExplicitFiniteGeneratorTubes.radius sign k ≤ ‖(q.2 : Plane)‖ := by
        rw [hn]
        calc ExplicitFiniteGeneratorTubes.radius sign k
            = ExplicitFiniteGeneratorTubes.radius sign k / normalRadius * normalRadius := (div_mul_cancel₀ _ hN.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hge (div_pos hr hN).le
      linarith
    · change ExplicitFiniteGeneratorTubes.tube sign k (e (e.symm q)) = _
      rw [e.apply_symm_apply]

/-- Membership in the literal original `cut`, as a set of block points. -/
theorem mem_cut_iff (p : FiniteKinkPlumbing.Space sign) :
    p ∈ Subtype.val '' ActualMultiportAnnularNext.cut sign ↔
      p ∈ ActualReembeddingContract.positiveBoundary sign ∧
        ∀ (k : Fin m) (q : ExplicitFiniteGeneratorTubes.SolidTorus sign k),
          ‖(q.2 : Plane)‖ < ExplicitFiniteGeneratorTubes.radius sign k → ExplicitFiniteGeneratorTubes.tube sign k q ≠ p := by
  constructor
  · rintro ⟨b,hb,rfl⟩
    refine ⟨b.property,fun k q hq he => hb (mem_iUnion.mpr ⟨k,q,hq,Subtype.ext he⟩)⟩
  · rintro ⟨hp,hno⟩
    refine ⟨⟨p,hp⟩,fun hin => ?_,rfl⟩
    obtain ⟨k,q,hq,he⟩ := mem_iUnion.mp hin
    exact hno k q hq (congrArg Subtype.val he)

end Block

open ActualStagePositiveBlockCoverNext

variable (T : LevelTree) (N : ℕ)

/-- The open root face never meets a non-root block (my open off-seam root patch). -/
theorem rootOpen_not_mem {d : ℕ} (hd : d ≤ N) (hd0 : d ≠ 0) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    stageBlock T N d hd v p ∉ stageRootMark T N '' ActualStagePositiveSuccessorProof.rootOpen T := by
  rintro ⟨a,_,he⟩
  apply ActualStageNegativeCornerProof.rootMark_mem_offSeamSet T N (rootVertex T) a
  have hm := ActualFiniteStageOffSeam.mem_otherBlocks T N hd
    (ActualFiniteStageOffSeam.index_ne_of_level_ne T (v := rootVertex T) (w := v) hd0) p
  rw [← he] at hm
  exact hm

theorem root_mem_rootOpen_iff (hd : 0 ≤ N) (p : FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T))) :
    stageBlock T N 0 hd (rootVertex T) p ∈ stageRootMark T N '' ActualStagePositiveSuccessorProof.rootOpen T ↔
      p ∈ FiniteCorrectedOuterMark.correctedMark (T.sign 0 (rootVertex T)) ''
        {a | ‖(a.2 : Plane)‖ < normalRadius} := by
  constructor
  · rintro ⟨a,ha,he⟩
    exact ⟨a,ha,isClosedEmbedding_stageBlock T N 0 hd (rootVertex T) |>.injective he⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,ha,rfl⟩

theorem keptParent_iff {m : ℕ} (sign : Fin m → Bool) (count : Fin m → ℕ) (p : FiniteKinkPlumbing.Space sign) :
    p ∈ ActualCorrectedAttachmentBoundary.keptParent sign count ↔
      p ∈ FiniteKinkBoundary.boundarySet sign ∧
        ∀ (k : Fin m) (q : ExplicitFiniteGeneratorTubes.SolidTorus sign k),
          ‖(q.2 : Plane)‖ < ExplicitFiniteGeneratorTubes.radius sign k → ExplicitFiniteGeneratorTubes.tube sign k q ≠ p := by
  change p ∈ FiniteKinkBoundary.boundarySet sign ∧
    p ∉ FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count) ''
      ActualCorrectedAttachmentBoundary.traceInterior count ↔ _
  rw [parentMark_open_iff]
  constructor
  · rintro ⟨hb,hn⟩
    exact ⟨hb,fun k q hq he => hn ⟨k,q,hq,he⟩⟩
  · rintro ⟨hb,hn⟩
    exact ⟨hb,fun ⟨k,q,hq,he⟩ => hn k q hq he⟩

theorem mem_localPiece_iff (d : ℕ) (v : Vertex T d) (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    p ∈ localPositivePiece T N d v ↔
      p ∈ incomingKept (T.sign d v) ∧
        (d < N → ∀ (k : Fin (T.kinkCount d v)) (q : ExplicitFiniteGeneratorTubes.SolidTorus (T.sign d v) k),
          ‖(q.2 : Plane)‖ < ExplicitFiniteGeneratorTubes.radius (T.sign d v) k →
            ExplicitFiniteGeneratorTubes.tube (T.sign d v) k q ≠ p) := by
  unfold localPositivePiece
  split_ifs with h
  · rw [mem_cut_iff,ActualStagePositiveSuccessorProof.blockPositive_eq]
    exact ⟨fun ⟨a,b⟩ => ⟨a,fun _ => b⟩,fun ⟨a,b⟩ => ⟨a,b h⟩⟩
  · rw [ActualStagePositiveSuccessorProof.blockPositive_eq]
    exact ⟨fun a => ⟨a,fun hl => absurd hl h⟩,fun ⟨a,_⟩ => a⟩

/-- **Clause 1.** -/
theorem preimage_eq (d : ℕ) (hd : d ≤ N) (v : Vertex T d) :
    stageBlock T N d hd v ⁻¹' positiveBoundary T N = localPositivePiece T N d v := by
  ext p
  change stageBlock T N d hd v p ∈ positiveBoundary T N ↔ _
  rw [ActualStagePositiveSuccessorProof.positiveBoundary_eq,mem_sdiff,stageBlock_mem_iff,mem_localPiece_iff]
  change ((p ∈ FiniteKinkBoundary.boundarySet (T.sign d v) ∧ (d ≠ 0 → p ∈ incomingKept (T.sign d v)) ∧
    (d < N → p ∈ ActualCorrectedAttachmentBoundary.keptParent (T.sign d v) (childCounts T d v))) ∧ _) ↔ _
  simp only [keptParent_iff]
  by_cases hd0 : d = 0
  · subst hd0
    obtain rfl := rootVertex_unique T v
    rw [root_mem_rootOpen_iff]
    change ((p ∈ FiniteKinkBoundary.boundarySet _ ∧ _ ∧ _) ∧ _) ↔
      (p ∈ FiniteKinkBoundary.boundarySet _ ∧ p ∉ FiniteCorrectedOuterMark.correctedMark _ '' _) ∧ _
    constructor
    · rintro ⟨⟨hb,_,hk⟩,hro⟩
      exact ⟨⟨hb,hro⟩,fun hl => (hk hl).2⟩
    · rintro ⟨⟨hb,hro⟩,hk⟩
      exact ⟨⟨hb,fun h => absurd rfl h,fun hl => ⟨hb,hk hl⟩⟩,hro⟩
  · have hro := rootOpen_not_mem T N hd hd0 v p
    constructor
    · rintro ⟨⟨_,hi,hk⟩,_⟩
      exact ⟨hi hd0,fun hl => (hk hl).2⟩
    · rintro ⟨hi,hk⟩
      exact ⟨⟨hi.1,fun _ => hi,fun hl => ⟨hi.1,hk hl⟩⟩,hro⟩

/-- **Clause 2.** -/
theorem cover : positiveBoundary T N = ⋃ d : Fin (N+1), ⋃ v : Vertex T d,
    stageBlock T N d (Nat.le_of_lt_succ d.isLt) v '' localPositivePiece T N d v := by
  ext x
  constructor
  · intro hx
    obtain ⟨d,hd,v,p,rfl⟩ := ActualFiniteStageOffSeam.exists_block T N x
    refine mem_iUnion.mpr ⟨⟨d,Nat.lt_succ_of_le hd⟩,mem_iUnion.mpr ⟨v,p,?_,rfl⟩⟩
    rw [← preimage_eq T N d (Nat.le_of_lt_succ (Nat.lt_succ_of_le hd)) v]
    exact hx
  · intro hx
    obtain ⟨d,hd'⟩ := mem_iUnion.mp hx
    obtain ⟨v,p,hp,rfl⟩ := mem_iUnion.mp hd'
    rw [← preimage_eq] at hp
    exact hp

/-! ## Clause 3 -/

theorem isClosed_localPiece (d : ℕ) (v : Vertex T d) : IsClosed (localPositivePiece T N d v) := by
  unfold localPositivePiece
  split_ifs
  · obtain ⟨W,R,hr,hRW,hscope⟩ := ActualMultiportAnnularProof.admissible_radii (T.sign d v)
    exact (isClosed_closure : IsClosed (ActualReembeddingContract.positiveBoundary (T.sign d v))).isClosedEmbedding_subtypeVal.isClosedMap
      _ (ActualMultiportAnnularProof.isClosed_cut (T.sign d v) W R hscope hr hRW)
  · exact isClosed_closure

theorem mapsTo_localPiece (d : ℕ) (hd : d ≤ N) (v : Vertex T d) :
    MapsTo (stageBlock T N d hd v) (localPositivePiece T N d v) (positiveBoundary T N) := by
  intro p hp
  rw [← preimage_eq T N d hd v] at hp
  exact hp

end Poincare4D.ActualStagePositiveBlockCoverProof

namespace Poincare4D.ActualStagePositiveBlockCoverProof
open Poincare4D.ActualStagePositiveBlockCoverNext ActualCorrectedInfiniteCasson

/-- **The frozen target.** -/
theorem stagePositiveBlockCoverTarget_holds : stagePositiveBlockCoverTarget := fun T N =>
  ⟨preimage_eq T N,cover T N,fun d hd v =>
    ⟨(isClosed_localPiece T N d v).isCompact,isClosed_localPiece T N d v,mapsTo_localPiece T N d hd v,
      ActualStagePositiveSuccessorProof.isClosedEmbedding_mapsTo_restrict (isClosedEmbedding_stageBlock T N d hd v)
        (isClosed_localPiece T N d v) _⟩⟩

end Poincare4D.ActualStagePositiveBlockCoverProof

#print axioms Poincare4D.ActualStagePositiveBlockCoverProof.stagePositiveBlockCoverTarget_holds
