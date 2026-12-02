import ActualSignedCoface
import CorrectedRegions

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.CassonDesignRealization.ArbitraryTree
open Set FiniteBranchingPlumbingTower
open PlacementContractR3 (FullHandle)

/-- The frozen whole-child statement in the original root handle. -/
def WholeChildStrictNesting : Prop :=
  ∀ (T : LevelTree) (d : ℕ) (v : Vertex T (d+1)),
    (region T (d+1) v : Set (FullHandle T)) ⊆
      interior (region T d (CassonGeometricControl.parent T d v))

/-- The same condition at the exact indexing of the defining-data field. -/
def DefiningRegionsStrictNesting : Prop :=
  ∀ (T : LevelTree) (n : ℕ) (v : Vertex T (n+2)),
    CorrectedPresentation.definingRegion T (n+1) v ⊆
      interior (CorrectedPresentation.definingRegion T n (T.children (n+1) v).1)

theorem definingRegion_eq_original (T : LevelTree) (n : ℕ) (v : Vertex T (n+1)) :
    (CorrectedPresentation.definingRegion T n v : Set (FullHandle T)) =
      region T (n+1) v := rfl

theorem definingRegion_eq_correctedData (T : LevelTree) :
    (CorrectedPresentation.topologicalData T).region = CorrectedPresentation.definingRegion T :=
  rfl

end Poincare4D.CassonDesignRealization.ArbitraryTree
