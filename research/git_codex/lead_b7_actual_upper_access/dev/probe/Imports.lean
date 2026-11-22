import B7AdjustedChildFamily
import R34Row4R2
import BlockFlatPieces

open Set
open scoped ContinuousMap
open Poincare4D PlacementContractR3 Thm51Rows34
open FiniteBranchingPlumbingTower (LevelTree)
#check R2.ComponentAccess.loopClass
#check R2.basedUpperImage
#check B7A.into_range
#check B7A.into_rootMark_eq
#check B7A.root_core_not_region
#check B7A.lowerSpine_model
#check Poincare4D.Thm51Rows34.one
#check ActualLowSpinePi1Proof.block_path_pushoff
#check ActualLowSpinePi1Proof.outside_core_iff
#check CassonDesignRealization.ArbitraryTree.node_trace
#check CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock
#check CassonDesignRealization.ArbitraryTree.block_outer
#check isPathConnected_iff_pathConnectedSpace
#check isPathConnected_iff
#check IsPathConnected.joinedIn
#check isPathConnected_iff_pairwise
#check Path.map_map
#check Path.cast
#check Path.ext
#check IsPreconnected.subset_left_of_subset_union
#check isClosed_iUnion_of_finite
#check isPathConnected_range
#check isPathConnected_univ
#check IsPathConnected.iUnion
#check IsPathConnected.iUnion_of_common
#check IsPathConnected.iUnion_of_directed
#check ContinuousMap.prodMk
#check FiniteBranchingPlumbingTower.rootVertex_unique
#check ThreeStageMeridian.meridianOutside
#check FiniteOuterCoordinates.circleCoordinate
#check DifferentialGeometry.Topology.loopCircle
example (T : LevelTree) : CompactSpace (Stage T 2) := inferInstance
example (T : LevelTree) : T2Space (Stage T 2) := inferInstance
example {n : ℕ} (sign : Fin n → Bool) : PathConnectedSpace (FiniteKinkPlumbing.Space sign) := inferInstance
