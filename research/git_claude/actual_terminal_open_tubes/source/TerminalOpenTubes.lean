import TerminalOpenTubesTarget
import Poincare4D.ExplicitFiniteTubeInterior

/-!
# CL-ACTUAL-TERMINAL-OPEN-TUBES: proof

For every original `T`, `N`, terminal `v : Vertex T N` and port `k`, the literal open normal disk interior of the
original explicit tube, `p ↦ stageBlock T N N le_rfl v (tube k (p.1, ⟨p.2, _⟩))` (`openTube`, root's `localIn` at the
top level), satisfies:

- **Embedding**: `stageBlock`, the subtype inclusion and the canonical open boundary tube
  `interiorBoundaryTube` are all embeddings.
- **Open range** (`isOpen_range_openTube`), transported, not inferred from a closed embedding:
  - The whole terminal tube lies on no OTHER block (`terminal_tube_not_other`). The same level is ruled out by
    `same_level`; the incoming parent by `adjacent_block_equal_iff` and root's `originalTube_not_negative`; far levels
    by `far_levels`. The terminal level has no outgoing children.
  - Hence the tube lies in my open `offSeamSet`, where `stageBlock` restricts to an open embedding
    (`isOpenEmbedding_restrict`). There the retained Stage boundary is the block's own boundary
    (`offSeam_boundary_iff`).
  - The canonical open boundary tube is the trace on `boundarySet` of an open `V`. Pushing `V` through the open
    restriction gives an open Stage set, whose trace on `PositiveBoundary T N` (⊆ retained, by my
    `positiveBoundary_eq`) is exactly the tube image.
- **Whole-negative avoidance**: my `tube_ne_rootMark`.
- **Zero section**: my SAME literal `terminalCircle` (`rfl`).
- **Dependent-port disjointness**: `same_level`, an injective `stageBlock`, `disjoint_tubes`.

No supplied chart, open image, embedding, collar or separation input. NOT claimed: the positive Stage collar (root's),
smooth/Kirby/prescribed framing, Casson moves, 4.3, CH, DET.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalOpenTubesProof
open Set Metric Topology Function
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane)
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageOffSeam
open ActualStagePositiveBlockCoverNext (localPositivePiece)

variable (T : LevelTree) (N : ℕ)

/-- The open-tube parameter space of a terminal port. -/
abbrev Param (v : Vertex T N) (k : Fin (T.kinkCount N v)) :=
  loopCircle × ball (0:Plane) (ExplicitFiniteGeneratorTubes.radius (T.sign N v) k)

/-- The literal closed-tube point of an open-tube parameter (all normal parameters kept). -/
def closedPoint (v : Vertex T N) (k : Fin (T.kinkCount N v)) (p : Param T N v k) :
    ExplicitFiniteGeneratorTubes.SolidTorus (T.sign N v) k :=
  (p.1,⟨p.2.val,ball_subset_closedBall p.2.property⟩)

/-- **A terminal tube point lies on no OTHER block** (no outgoing children at the terminal level; the incoming parent
meets the block only along its corrected negative face, which the tube avoids). -/
theorem terminal_tube_not_other {e : ℕ} (he : e ≤ N) (w : Vertex T e) (q' : FiniteKinkPlumbing.Space (T.sign e w))
    (v : Vertex T N) (k : Fin (T.kinkCount N v)) (q : ExplicitFiniteGeneratorTubes.SolidTorus (T.sign N v) k)
    (hne : (⟨e,w⟩ : InfiniteCorrected.Index T) ≠ ⟨N,v⟩)
    (h : stageBlock T N e he w q' = stageBlock T N N le_rfl v (ExplicitFiniteGeneratorTubes.tube (T.sign N v) k q)) :
    False := by
  rcases Nat.lt_or_ge e N with hlt | hge
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hs | hf
    · subst hs
      have hv := adjacent_level T (e+1) h
      subst hv
      obtain ⟨a0,_,hb⟩ := (InfiniteCorrected.adjacent_block_equal_iff T e v _ _).mp (nodeBlock_eq_of_stage T (e+1) h)
      exact ActualFiniteStageRays.originalTube_not_negative (T.sign (e+1) v) k q ⟨a0,hb.symm⟩
    · exact far_levels T N (Nat.succ_le_of_lt hf) _ _ h
  · have heN : e = N := le_antisymm he hge
    subst heN
    have hv := same_level T e h
    subst hv
    exact hne rfl

theorem terminal_tube_offSeam (v : Vertex T N) (k : Fin (T.kinkCount N v))
    (q : ExplicitFiniteGeneratorTubes.SolidTorus (T.sign N v) k) :
    stageBlock T N N le_rfl v (ExplicitFiniteGeneratorTubes.tube (T.sign N v) k q) ∈ offSeamSet T N N v := by
  intro hx
  obtain ⟨e,hx⟩ := mem_iUnion.mp hx
  obtain ⟨w,hx⟩ := mem_iUnion.mp hx
  obtain ⟨hne,q',hq'⟩ := hx
  exact terminal_tube_not_other T N (Nat.le_of_lt_succ e.isLt) w q' v k q hne hq'

theorem tube_mem_top (v : Vertex T N) (k : Fin (T.kinkCount N v))
    (q : ExplicitFiniteGeneratorTubes.SolidTorus (T.sign N v) k) :
    ExplicitFiniteGeneratorTubes.tube (T.sign N v) k q ∈ localPositivePiece T N N v := by
  have h : ¬ N < N := lt_irrefl N
  simp only [localPositivePiece, ite_eq_right h]
  exact ActualAttachingCoreNDR.originalTube_mem_positive (T.sign N v) k q

/-- The literal open tube in the top local piece. -/
def localTube (v : Vertex T N) (k : Fin (T.kinkCount N v)) :
    C(Param T N v k, ActualFiniteStageRays.LocalBoundary T N N v) :=
  ⟨fun p => ⟨ExplicitFiniteGeneratorTubes.tube (T.sign N v) k (closedPoint T N v k p),tube_mem_top T N v k _⟩,
    ((ExplicitFiniteGeneratorTubes.tube (T.sign N v) k).continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).subtype_mk _⟩

/-- **The terminal open tube** in the Stage positive boundary: root's `localIn` at the top level. -/
def openTube (v : Vertex T N) (k : Fin (T.kinkCount N v)) : C(Param T N v k, PositiveBoundary T N) :=
  (ActualFiniteStageRays.localIn T N N v le_rfl).comp (localTube T N v k)

theorem openTube_val (v : Vertex T N) (k : Fin (T.kinkCount N v)) (p : Param T N v k) :
    (openTube T N v k p).val = stageBlock T N N le_rfl v (ExplicitFiniteGeneratorTubes.tube (T.sign N v) k
      (p.1,⟨p.2.val,ball_subset_closedBall p.2.property⟩)) := rfl

theorem isEmbedding_openTube (v : Vertex T N) (k : Fin (T.kinkCount N v)) : IsEmbedding (openTube T N v k) := by
  apply (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
  have he : Subtype.val ∘ openTube T N v k = stageBlock T N N le_rfl v ∘ Subtype.val ∘
      ExplicitFiniteGeneratorTubes.interiorBoundaryTube (T.sign N v) k := rfl
  rw [he]
  exact (isClosedEmbedding_stageBlock T N N le_rfl v).isEmbedding.comp (IsEmbedding.subtypeVal.comp
    (ExplicitFiniteGeneratorTubes.isOpenEmbedding_interiorBoundaryTube (T.sign N v) k).isEmbedding)

/-- **Open range**: the image is the trace on `PositiveBoundary T N` of an open Stage set, obtained by pushing the
canonical open boundary tube through the open off-seam restriction of `stageBlock`. -/
theorem isOpen_range_openTube (v : Vertex T N) (k : Fin (T.kinkCount N v)) : IsOpen (range (openTube T N v k)) := by
  set F := stageBlock T N N le_rfl v with hF
  set B := ExplicitFiniteGeneratorTubes.interiorBoundaryTube (T.sign N v) k with hB
  obtain ⟨V,hVo,hV⟩ := isOpen_induced_iff.mp
    (ExplicitFiniteGeneratorTubes.isOpenEmbedding_interiorBoundaryTube (T.sign N v) k).isOpen_range
  have hR := isOpenEmbedding_restrict (isClosedEmbedding_stageBlock T N N le_rfl v).isEmbedding
    (isOpen_offSeamSet T N N v) (offSeam_subset_range T N N le_rfl v)
  let O : Set (Stage T N) := (fun x : F ⁻¹' offSeamSet T N N v => F x.val) '' {x | x.val ∈ V}
  have hO : IsOpen O := hR.isOpenMap _ (hVo.preimage continuous_subtype_val)
  have hrange : range (openTube T N v k) = Subtype.val ⁻¹' O := by
    ext a
    constructor
    · rintro ⟨p,rfl⟩
      refine ⟨⟨ExplicitFiniteGeneratorTubes.tube (T.sign N v) k (closedPoint T N v k p),
        terminal_tube_offSeam T N v k _⟩,?_,rfl⟩
      have hm : B p ∈ Subtype.val ⁻¹' V := by rw [hV]; exact ⟨p,rfl⟩
      exact hm
    · rintro ⟨x,hxV,hxa⟩
      have hret : a.val ∈ ActualStageRetainedBoundary.retainedStageBoundary T N := by
        have ha : a.val ∈ positiveBoundary T N := a.property
        rw [ActualStagePositiveSuccessorProof.positiveBoundary_eq] at ha
        exact ha.1
      have hb : x.val ∈ FiniteKinkBoundary.boundarySet (T.sign N v) := by
        apply (offSeam_boundary_iff T N N le_rfl v x.val x.property).mp
        change F x.val ∈ _
        have hxa' : F x.val = a.val := hxa
        rw [hxa']
        exact hret
      have hpre : (⟨x.val,hb⟩ : FiniteKinkBoundary.BoundarySpace (T.sign N v)) ∈ Subtype.val ⁻¹' V := hxV
      rw [hV] at hpre
      obtain ⟨p,hp⟩ := hpre
      refine ⟨p,Subtype.ext ?_⟩
      have hp' := congrArg Subtype.val hp
      change ExplicitFiniteGeneratorTubes.tube (T.sign N v) k (closedPoint T N v k p) = x.val at hp'
      rw [openTube_val]
      change F (ExplicitFiniteGeneratorTubes.tube (T.sign N v) k (closedPoint T N v k p)) = a.val
      rw [hp']
      exact hxa
  rw [hrange]
  exact hO.preimage continuous_subtype_val

theorem isOpenEmbedding_openTube (v : Vertex T N) (k : Fin (T.kinkCount N v)) : IsOpenEmbedding (openTube T N v k) :=
  ⟨isEmbedding_openTube T N v k,isOpen_range_openTube T N v k⟩

theorem openTube_not_negative (v : Vertex T N) (k : Fin (T.kinkCount N v)) (p : Param T N v k) :
    (openTube T N v k p).val ∉ negativeFace T N := by
  rintro ⟨a,ha⟩
  exact ActualTerminalAttachingCirclesProof.tube_ne_rootMark T N le_rfl v k (closedPoint T N v k p) (rootVertex T) a ha

theorem openTube_zero (v : Vertex T N) (k : Fin (T.kinkCount N v)) (z : loopCircle) :
    openTube T N v k (z,⟨0,mem_ball_self (ExplicitFiniteGeneratorTubes.radius_pos (T.sign N v) k)⟩) =
      ActualTerminalAttachingCirclesProof.terminalCircle T N v k z := rfl

theorem ports_disjoint (i j : Σ v : Vertex T N, Fin (T.kinkCount N v)) (hij : i ≠ j) :
    Disjoint
      (range fun p : loopCircle × ball (0:Plane) (ExplicitFiniteGeneratorTubes.radius (T.sign N i.1) i.2) =>
        stageBlock T N N le_rfl i.1 (ExplicitFiniteGeneratorTubes.tube (T.sign N i.1) i.2
          (p.1,⟨p.2.val,ball_subset_closedBall p.2.property⟩)))
      (range fun p : loopCircle × ball (0:Plane) (ExplicitFiniteGeneratorTubes.radius (T.sign N j.1) j.2) =>
        stageBlock T N N le_rfl j.1 (ExplicitFiniteGeneratorTubes.tube (T.sign N j.1) j.2
          (p.1,⟨p.2.val,ball_subset_closedBall p.2.property⟩))) := by
  obtain ⟨v,k⟩ := i
  obtain ⟨v',k'⟩ := j
  rw [Set.disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨p',hp'⟩
  have hv := same_level T N hp'
  subst hv
  have h := (isClosedEmbedding_stageBlock T N N le_rfl v').injective hp'
  have hk : k' ≠ k := by
    rintro rfl
    exact hij rfl
  exact disjoint_left.mp (ExplicitFiniteGeneratorTubes.disjoint_tubes (T.sign N v') hk) ⟨_,rfl⟩ ⟨_,h.symm⟩

/-- **The frozen target.** -/
theorem terminalOpenTubesTarget_holds : ActualTerminalOpenTubesNext.terminalOpenTubesTarget := fun T N =>
  ⟨fun v k => ⟨openTube T N v k,openTube_val T N v k,isOpenEmbedding_openTube T N v k,
      openTube_not_negative T N v k,openTube_zero T N v k⟩,
    ports_disjoint T N⟩

end Poincare4D.ActualTerminalOpenTubesProof

#print axioms Poincare4D.ActualTerminalOpenTubesProof.terminalOpenTubesTarget_holds
