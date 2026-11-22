import I4UStage1R24
import I4UHalfCorePreserve
import I4UBandReflect
import I4UPairedSquareClass
import I4UInteriorDiskPush
import I4UHalfPrepRetract
import I4UPathSubdiv
import I4UDisk2Lift
import I4UDisk1Straighten
import I4UFrontierRelPi1
import I4UFrontierRelPi1Half
import I4UHalfPrepR2
import I4UHomotopicHalfArc

/-! Full-packet signature & axiom audit for `I4U` (`LEAD-R17-H1-I4R24`). -/
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4U

-- Gate root 1 (T2): exact required type on arbitrary R
#check (i4Stage1ConnectedR24_holds :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
    (R : OriginalCountableMorseDecomposition.OriginalRealization U),
    I4T.I4Stage1ConnectedR24 R)

-- Gate root 2 (T3): exact required type on arbitrary R
#check (i4GeometryWR22_of_half_prep_leaf :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
    (R : OriginalCountableMorseDecomposition.OriginalRealization U),
    I4T.I4Stage2ConnectedHalfPrepLeaf R → I4C.i4GeometryWR22 R)

-- Rule 3.5 repaired & T4 headline signatures
#check @i4Stage2ConnectedR24_of_half_prep_leaf_R2
#check @i4GeometryWR22_of_half_prep_leaf_R2
#check @i4Stage2ConnectedHalfPrepLeafR2_of_homotopic_half_arc
#check @i4GeometryWR22_of_homotopic_half_arc

-- Axiom audits on ALL headline theorems
#print axioms i4Stage1ConnectedR24_holds
#print axioms i4GeometryWR22_of_half_prep_leaf
#print axioms stage1ConnectedR24_removes_arch_on_archTail
#print axioms exists_anchored_r24_stage1_discharged
#print axioms connectedStage2Core_and_archFree_of_single_half_one
#print axioms half_prep_holds_at_zero_of_interior_frontier
#print axioms b1_eq_b2_of_core_above_prev
#print axioms b1_eq_b2_of_disk_above_prev
#print axioms bandRelPi1From_self_of_single_half_one
#print axioms connected_frontier_class_has_band_paired_square_and_disk
#print axioms frontier_disk_push_into_interiorStratum
#print axioms half_retract_disk_to_interior_frontier
#print axioms disk2_attachment_lifts_paths
#print axioms disk1_attachment_straightens_paths
#print axioms frontierRelPi1InBand_of_single_interior_two
#print axioms frontierRelPi1InBand_of_single_half_one
#print axioms i4Stage2ConnectedR24_of_half_prep_leaf_R2
#print axioms i4GeometryWR22_of_half_prep_leaf_R2
#print axioms exists_anchored_r24_half_prep_R2
#print axioms i4Stage2ConnectedHalfPrepLeafR2_of_homotopic_half_arc
#print axioms i4GeometryWR22_of_homotopic_half_arc
#print axioms exists_anchored_r24_homotopic_half_arc

end Poincare4D.H1.Handle.I4U
