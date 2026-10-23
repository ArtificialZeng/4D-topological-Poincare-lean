import TerminalAttachingCirclesTarget
import StageSpineSeam

/-!
# CL-ACTUAL-TERMINAL-ATTACHING-CIRCLES: first-package proof

For every original `T`, `N`, terminal `v : Vertex T N` and port `k`, the literal original generator circle
`coreCircle (T.sign N v) k = tube k (·, center)`, pushed into the SAME Stage by `stageBlock`:

- **lifts to the Stage positive boundary** (`terminalCircle`). At the top level the local piece is the whole block
  positive boundary (`coreCircle_mem_top`, via the original `originalTube_mem_positive`); root's `localIn T N N v` is
  the lift;
- **is a closed embedding**: a continuous injection (an injective `stageBlock` and `injective_coreCircle`) from the
  compact `loopCircle` into a T2 space;
- **avoids the WHOLE `negativeFace T N`** (`tube_ne_rootMark`, by the actual quotient classification):
  - same level: an injective `stageBlock`, then root's `originalTube_not_negative`;
  - adjacent: `adjacent_block_equal_iff` puts the tube point in the child's `correctedMark` range, which
    `originalTube_not_negative` forbids;
  - far: `far_levels`;
- **separates ports**: same vertex via `disjoint_tubes`; different vertices via `same_level`.

No supplied circle, chart or rebuilt tube. NOT claimed: zero-time projection injectivity, boundary layers/annuli
(root's), smooth/locally-flat/Kirby structure, 4.3, CH, DET.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalAttachingCirclesProof
open Set Topology Function
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageOffSeam
open ActualStagePositiveBlockCoverNext (localPositivePiece)

variable (T : LevelTree) (N : ℕ)

/-- An original explicit tube point of ANY block never meets the root's corrected marking in the Stage (actual
same/adjacent/far quotient classification). The level-0 vertex `u` is a variable so the classification can substitute. -/
theorem tube_ne_rootMark {d : ℕ} (hd : d ≤ N) (v : Vertex T d) (k : Fin (T.kinkCount d v))
    (q : ExplicitFiniteGeneratorTubes.SolidTorus (T.sign d v) k) (u : Vertex T 0)
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount 0 u)) :
    stageBlock T N 0 (Nat.zero_le N) u (FiniteCorrectedOuterMark.correctedMark (T.sign 0 u) a) ≠
      stageBlock T N d hd v (ExplicitFiniteGeneratorTubes.tube (T.sign d v) k q) := by
  intro ha
  obtain _ | _ | d := d
  · have hv := same_level T N ha
    subst hv
    have h := (isClosedEmbedding_stageBlock T N 0 _ u).injective ha
    exact ActualFiniteStageRays.originalTube_not_negative (T.sign 0 u) k q ⟨a,h⟩
  · have hv := adjacent_level T N ha
    subst hv
    obtain ⟨a0,_,hb⟩ := (InfiniteCorrected.adjacent_block_equal_iff T 0 v _ _).mp (nodeBlock_eq_of_stage T N ha)
    exact ActualFiniteStageRays.originalTube_not_negative (T.sign (0+1) v) k q ⟨a0,hb.symm⟩
  · exact far_levels T N (by omega) _ _ ha

/-- At the top level the local piece is the whole block positive boundary, so the original generator circle lies in
it. -/
theorem coreCircle_mem_top (v : Vertex T N) (k : Fin (T.kinkCount N v)) (z : loopCircle) :
    ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v) k z ∈ localPositivePiece T N N v := by
  have h : ¬ N < N := lt_irrefl N
  simp only [localPositivePiece, ite_eq_right h]
  exact ActualAttachingCoreNDR.originalTube_mem_positive (T.sign N v) k (z,ExplicitFiniteGeneratorTubes.center _ k)

/-- The literal generator circle in the top local piece. -/
def localCircle (v : Vertex T N) (k : Fin (T.kinkCount N v)) :
    C(loopCircle, ActualFiniteStageRays.LocalBoundary T N N v) :=
  ⟨fun z => ⟨ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v) k z,coreCircle_mem_top T N v k z⟩,
    (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v) k).continuous.subtype_mk _⟩

/-- **The terminal attaching circle** in the Stage positive boundary: root's `localIn` at the top level. -/
def terminalCircle (v : Vertex T N) (k : Fin (T.kinkCount N v)) : C(loopCircle, PositiveBoundary T N) :=
  (ActualFiniteStageRays.localIn T N N v le_rfl).comp (localCircle T N v k)

theorem terminalCircle_val (v : Vertex T N) (k : Fin (T.kinkCount N v)) (z : loopCircle) :
    (terminalCircle T N v k z).val =
      stageBlock T N N le_rfl v (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v) k z) := rfl

theorem injective_terminalCircle (v : Vertex T N) (k : Fin (T.kinkCount N v)) :
    Injective (terminalCircle T N v k) := by
  intro z z' h
  have h1 := congrArg Subtype.val h
  rw [terminalCircle_val, terminalCircle_val] at h1
  exact ExplicitFiniteGeneratorTubes.injective_coreCircle _ k
    ((isClosedEmbedding_stageBlock T N N le_rfl v).injective h1)

theorem isClosedEmbedding_terminalCircle (v : Vertex T N) (k : Fin (T.kinkCount N v)) :
    IsClosedEmbedding (terminalCircle T N v k) :=
  (terminalCircle T N v k).continuous.isClosedEmbedding (injective_terminalCircle T N v k)

theorem terminalCircle_not_negative (v : Vertex T N) (k : Fin (T.kinkCount N v)) (z : loopCircle) :
    (terminalCircle T N v k z).val ∉ negativeFace T N := by
  rintro ⟨a,ha⟩
  rw [terminalCircle_val] at ha
  exact tube_ne_rootMark T N le_rfl v k (z,ExplicitFiniteGeneratorTubes.center _ k) (rootVertex T) a ha

theorem ports_disjoint (v : Vertex T N) (k k' : Fin (T.kinkCount N v)) (hk : k ≠ k') :
    Disjoint (range fun z => stageBlock T N N le_rfl v (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v) k z))
      (range fun z => stageBlock T N N le_rfl v (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v) k' z)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,rfl⟩ ⟨z',hz'⟩
  have h := (isClosedEmbedding_stageBlock T N N le_rfl v).injective hz'
  exact disjoint_left.mp (ExplicitFiniteGeneratorTubes.disjoint_tubes (T.sign N v) hk)
    ⟨(z,ExplicitFiniteGeneratorTubes.center _ k),rfl⟩ ⟨(z',ExplicitFiniteGeneratorTubes.center _ k'),h⟩

theorem vertices_disjoint (v v' : Vertex T N) (k : Fin (T.kinkCount N v)) (k' : Fin (T.kinkCount N v'))
    (hv : v ≠ v') :
    Disjoint (range fun z => stageBlock T N N le_rfl v (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v) k z))
      (range fun z => stageBlock T N N le_rfl v' (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v') k' z)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,rfl⟩ ⟨z',hz'⟩
  exact hv (same_level T N hz').symm

/-- **The frozen first-package target.** -/
theorem terminalAttachingCirclesTarget_holds :
    ActualTerminalAttachingCirclesNext.terminalAttachingCirclesTarget := fun T N =>
  ⟨fun v k => ⟨terminalCircle T N v k,terminalCircle_val T N v k,isClosedEmbedding_terminalCircle T N v k,
      terminalCircle_not_negative T N v k⟩,
    ports_disjoint T N,vertices_disjoint T N⟩

end Poincare4D.ActualTerminalAttachingCirclesProof

#print axioms Poincare4D.ActualTerminalAttachingCirclesProof.terminalAttachingCirclesTarget_holds
