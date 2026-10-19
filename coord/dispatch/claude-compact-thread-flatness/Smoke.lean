import DesignThreadFlat
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
noncomputable section
open Set Metric Topology Function
open Poincare4D.BingShrinking Poincare4D.BingShrinking.Whitehead
namespace CompactThreadTaskContract
-- Statement only: no proof is supplied or claimed here.
def DeliveryA (D : DesignTree) {X : Type*} [MetricSpace X]
    (e : OpenPartialHomeomorph Ambient X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ D.stage e 0 ⊆ interior K ∧ K ⊆ e.target ∧
    ∀ i : D.ThreadDiskIndex, IsFlatTwoCell {x : K | (x : X) ∈ D.threadDisk e i}
def DeliveryB (D : DesignTree) {X : Type*} [MetricSpace X]
    (e : OpenPartialHomeomorph Ambient X) (he : solidTorus 2 ⊆ e.source) : Prop :=
  ∃ K : Set X, IsCompact K ∧ D.stage e 0 ⊆ interior K ∧ K ⊆ e.target ∧
    ∀ i : D.ThreadDiskIndex,
      IsFlatTwoCell {x : K | (x : X) ∈ D.threadDisk e i} ∧
      NearHomeomorphismRel (restrictPiece (D.designQuotMap e he) K)
        {x : K | (x : X) ∈ D.threadDisk e i} ∧
      IsFlatTwoCell ((restrictPiece (D.designQuotMap e he) K) ''
        {x : K | (x : X) ∈ D.threadDisk e i})
#check nearHomeomorphismRel_restrictPiece_off
#check NearHomeomorphismRel.image_flatTwoCell
#check DesignTree.shrinksInside_rel_disk
#check DesignTree.threadDisk_flat
#check IsCompact.exists_cthickening_subset_open
#check IsCompact.exists_isCompact_cthickening
#check Metric.thickening_subset_interior_cthickening
end CompactThreadTaskContract
