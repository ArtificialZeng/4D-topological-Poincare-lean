import PlacementSuppliersR3
import CorrectedFiniteConsumers
import CorrectedCarrier

/-! The unfilled finite adjunction prefix, with exactly its original corrected
seams, compared with the actual R3 finite subspace. No raw-carrier or geometric
realization hypothesis occurs in this statement. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.CorrectedPrefixComparison
open FiniteBranchingPlumbingTower

/-- One coherent comparison for every finite depth, retaining whole blocks and
whole closed root tori, including the base-stage original block coordinates. -/
structure Comparison (T : LevelTree) where
  e : ∀ m : ℕ, ActualCorrectedInfiniteCasson.Stage T m ≃ₜ PlacementContractR3.Stage T m
  block_eq : ∀ (m d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v)),
    e m (ActualCorrectedInfiniteCasson.stageBlock T m d hd v p) = PlacementContractR3.blockIn T m d hd v p
  root_eq : ∀ (m : ℕ) (a : PlacementContractR3.RootTorus T),
    e m (ActualCorrectedInfiniteCasson.stageRootMark T m a) = PlacementContractR3.rootMark T m a
  naturality : ∀ {n m : ℕ} (h : n ≤ m) (x : ActualCorrectedInfiniteCasson.Stage T n),
    e m (ActualCorrectedInfiniteCasson.stageMap T h x) = PlacementContractR3.stageMap T h (e n x)
  base_eq : ∀ p : FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T)),
    e 0 (ActualCorrectedInfiniteCasson.rootStageHomeomorph T p) = PlacementContractR3.blockIn T 0 0 le_rfl (rootVertex T) p

def prefixComparisonTarget : Prop := ∀ T : LevelTree, Nonempty (Comparison T)

end Poincare4D.CorrectedPrefixComparison
