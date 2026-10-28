import MixedPlumbingShrink
import MixedCellGeometry
import FiniteMixedNeighborhoods

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalFiniteMixedPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualDoublePointPlumbing

/-- Actual simultaneous finite plumbing: select disjoint physical open
neighborhoods, then SHRINK each old plumbing into its neighborhood. The two
source-footprint separations follow under the original maps from that same
physical separation. The empty actual pair set is included. -/
theorem finiteMixedPlumbingTarget_holds : finiteMixedPlumbingTarget := by
  intro X _ _ _ _ f g hf hg S K hFinite hInjective hPointwise
  let : Finite (MixedPairs f g S K) := hFinite.to_subtype
  obtain ⟨U,hOpen,hMem,hDisjoint⟩ :=
    finite_injective_open_separation (fun p : MixedPairs f g S K => f p.val.1) hInjective
  choose P _hChart _hRadius hNeighborhood _hSubcell using
    (fun p : MixedPairs f g S K => mixedPlumbingShrinkTarget_holds X f g hf hg S K
      p.val.1 p.val.2 (f p.val.1) (Classical.choice (hPointwise p))
      (U p) (hOpen p) (hMem p))
  have hd : Pairwise (fun p p' => Disjoint (P p).neighborhood (P p').neighborhood) := by
    intro p p' hne
    exact (hDisjoint hne).mono (fun _ hz => (hNeighborhood p hz).2)
      (fun _ hz => (hNeighborhood p' hz).2)
  refine ⟨{
    finite_pairs := hFinite
    physical_image_injective := hInjective
    localData := P
    neighborhoods_disjoint := hd
    cells_disjoint := ?_
    left_source_disjoint := ?_
    right_source_disjoint := ?_
    compact_support := isCompact_iUnion (fun p => mixedCell_isCompact (P p)) }⟩
  · intro p p' hne
    exact (hd hne).mono (mixedCell_subset_neighborhood (P p))
      (mixedCell_subset_neighborhood (P p'))
  · intro p p' hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact Set.disjoint_left.mp (hd hne)
      (left_source_mapsTo (P p) hz) (left_source_mapsTo (P p') hz')
  · intro p p' hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact Set.disjoint_left.mp (hd hne)
      (right_source_mapsTo (P p) hz) (right_source_mapsTo (P p') hz')

end Poincare4D.ActualOriginalFiniteMixedPlumbing
#print axioms Poincare4D.ActualOriginalFiniteMixedPlumbing.finiteMixedPlumbingTarget_holds
