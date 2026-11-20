import R10FModelFrame
import ActualCorrectedStageAdjunction

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.RawStages

open FiniteBranchingPlumbingTower
open CassonDesignRealization.ArbitraryTree (isClosedEmbedding_nodeBlock)
open FiniteCorrectedOuterMark (correctedMark markingTwist)

abbrev Corrected (T : LevelTree) (m : ℕ) := PlacementContractR3.Stage T m
abbrev Raw (T : LevelTree) (m : ℕ) := FiniteBranchingPlumbingTower.Stage T m
abbrev Block (T : LevelTree) (d : ℕ) (v : Vertex T d) := FiniteKinkPlumbing.Space (T.sign d v)

def rawFrontierBlock (T : LevelTree) (m : ℕ) (v : Vertex T m) :
    C(Block T m v, Raw T m) :=
  (frontierInclusion T m).comp ⟨fun p => ⟨v, p⟩,
    continuous_sigmaMk (σ := fun w : Vertex T m => Block T m w)⟩

theorem correctedBlock_embedding (T : LevelTree) (m d : ℕ) (h : d ≤ m) (v : Vertex T d) :
    IsEmbedding (PlacementContractR3.blockIn T m d h v) :=
  IsEmbedding.of_comp (PlacementContractR3.blockIn T m d h v).continuous continuous_subtype_val
    (isClosedEmbedding_nodeBlock T d v).isEmbedding

private theorem correctedRoot_surj (T : LevelTree) :
    Function.Surjective (PlacementContractR3.blockIn T 0 0 le_rfl (rootVertex T)) := by
  intro x
  obtain ⟨d, hd⟩ := mem_iUnion.mp x.property
  have hd0 : d = 0 := Fin.eq_zero d
  subst d
  obtain ⟨v, p, hp⟩ := mem_iUnion.mp hd
  have hv : v = rootVertex T := rootVertex_unique T v
  subst v
  exact ⟨p, Subtype.ext hp⟩

private theorem rawRoot_surj (T : LevelTree) :
    Function.Surjective (rawFrontierBlock T 0 (rootVertex T)) := by
  intro x
  change Frontier T 0 at x
  rcases x with ⟨v, p⟩
  have hv : v = rootVertex T := rootVertex_unique T v
  subst v
  exact ⟨p, rfl⟩

private theorem rawFrontier_embedding (T : LevelTree) (m : ℕ) (v : Vertex T m) :
    IsClosedEmbedding (rawFrontierBlock T m v) :=
  (isClosedEmbedding_frontierInclusion T m).comp
    (@IsClosedEmbedding.sigmaMk (Vertex T m) (fun w => Block T m w) (fun _ => inferInstance) v)

def zeroComparison (T : LevelTree) : Corrected T 0 ≃ₜ Raw T 0 :=
  ((correctedBlock_embedding T 0 0 le_rfl (rootVertex T)).toHomeomorphOfSurjective
    (correctedRoot_surj T)).symm.trans
    ((rawFrontier_embedding T 0 (rootVertex T)).isEmbedding.toHomeomorphOfSurjective (rawRoot_surj T))

theorem zeroComparison_block (T : LevelTree) (v : Vertex T 0) (p : Block T 0 v) :
    zeroComparison T (PlacementContractR3.blockIn T 0 0 le_rfl v p) =
      rawFrontierBlock T 0 v p := by
  have h := rootVertex_unique T v
  subst v
  let e := (correctedBlock_embedding T 0 0 le_rfl (rootVertex T)).toHomeomorphOfSurjective
    (correctedRoot_surj T)
  change rawFrontierBlock T 0 (rootVertex T) (e.symm (e p)) = _
  rw [e.symm_apply_apply]

theorem zeroComparison_mark (T : LevelTree) (a : PlacementContractR3.RootTorus T) :
    zeroComparison T (PlacementContractR3.rootMark T 0 a) = Consumers.rootAttaching T 0 a :=
  zeroComparison_block T (rootVertex T) (correctedMark (T.sign 0 (rootVertex T)) a)

end Poincare4D.R10F.RawStages
