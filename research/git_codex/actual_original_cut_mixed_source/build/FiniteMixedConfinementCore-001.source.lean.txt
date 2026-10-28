import CutMixedSourceTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalCutMixedSource
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing

/-- Reshrink an actual finite family into caller A while exposing all SAME-
chart/subcell/neighborhood relations; do not infer them from a hidden witness. -/
theorem finiteMixedConfinementTarget_holds : finiteMixedConfinementTarget := by
  intro X _ _ _ _ f g hf hg S K Q A hA hCenter
  let : Finite (MixedPairs f g S K) := Q.finite_pairs.to_subtype
  choose P hChart hRadius hNeighborhood hSubcell using
    (fun p : MixedPairs f g S K => mixedPlumbingShrinkTarget_holds X f g hf hg S K
      p.val.1 p.val.2 (f p.val.1) (Q.localData p) A hA (hCenter p))
  have hd : Pairwise (fun p p' => Disjoint (P p).neighborhood (P p').neighborhood) := by
    intro p p' hne
    exact (Q.neighborhoods_disjoint hne).mono (fun _ hz => (hNeighborhood p hz).1)
      (fun _ hz => (hNeighborhood p' hz).1)
  let Q' : FiniteMixedPlumbingFamily f g S K := {
    finite_pairs := Q.finite_pairs
    physical_image_injective := Q.physical_image_injective
    localData := P
    neighborhoods_disjoint := hd
    cells_disjoint := by
      intro p p' hne
      exact (hd hne).mono (mixedCell_subset_neighborhood (P p))
        (mixedCell_subset_neighborhood (P p'))
    left_source_disjoint := by
      intro p p' hne
      apply Set.disjoint_left.mpr
      intro z hz hz'
      exact Set.disjoint_left.mp (hd hne)
        (left_source_mapsTo (P p) hz) (left_source_mapsTo (P p') hz')
    right_source_disjoint := by
      intro p p' hne
      apply Set.disjoint_left.mpr
      intro z hz hz'
      exact Set.disjoint_left.mp (hd hne)
        (right_source_mapsTo (P p) hz) (right_source_mapsTo (P p') hz')
    compact_support := isCompact_iUnion (fun p => mixedCell_isCompact (P p)) }
  exact ⟨Q',fun p => ⟨hChart p,hRadius p,hNeighborhood p,hSubcell p⟩⟩

end Poincare4D.ActualOriginalCutMixedSource
#print axioms Poincare4D.ActualOriginalCutMixedSource.finiteMixedConfinementTarget_holds
