import CorrectedFiniteConsumers

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology Function
namespace Poincare4D.ActualCorrectedInfiniteCasson
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree

theorem raw_correctedFiniteRelationTarget :
  ∀ (T : LevelTree) (n : ℕ) (x y : PrefixBlocks T n),
    PrefixGenerated T n x y ↔ InfiniteCorrected.Generated T x.val y.val := by
  exact correctedFiniteRelationTarget_holds

theorem raw_correctedFiniteEmbeddingTarget :
  ∀ (T : LevelTree) (n : ℕ), IsClosedEmbedding (inclusion T n) ∧
    ∀ (d : ℕ) (hd : d ≤ n) (v : Vertex T d)
      (p : FiniteKinkPlumbing.Space (T.sign d v)),
      inclusion T n (stageBlock T n d hd v p)=InfiniteCorrected.blockIn T d v p := by
  exact correctedFiniteEmbeddingTarget_holds

theorem raw_correctedFiniteFinalTopologyTarget :
  ∀ (T : LevelTree) (Y : Type) [TopologicalSpace Y] (f : InfiniteCorrected.BlockUnion T → Y),
    Continuous f ↔ ∀ n, Continuous (f ∘ inclusion T n) := by
  exact correctedFiniteFinalTopologyTarget_holds

theorem raw_correctedColimitTarget :
  ∀ (T : LevelTree) (Y : Type) [TopologicalSpace Y]
    (f : (n : ℕ) → C(Stage T n,Y)),
    (∀ n x, f (n+1) (stageMap T (Nat.le_succ n) x)=f n x) →
    ∃! F : C(InfiniteCorrected.BlockUnion T,Y),
      ∀ n x, F (inclusion T n x)=f n x := by
  exact correctedColimitTarget_holds

def raw_finiteWindowHomeomorph (T : LevelTree) (n : ℕ) :
    Stage T n ≃ₜ unfilledWindowSet T n := finiteWindowHomeomorph T n

theorem raw_finiteWindowHomeomorph_block (T : LevelTree) (n d : ℕ) (hd : d ≤ n)
    (v : Vertex T d) (a : Windows.Occurrence T n 0 (rootVertex T) d v)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    (finiteWindowHomeomorph T n (stageBlock T n d hd v p)).val=Windows.occurrenceIn a p :=
  finiteWindowHomeomorph_block T n d hd v a p

end Poincare4D.ActualCorrectedInfiniteCasson
