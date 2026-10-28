import SelfPhysicalSourceLemmas
import SelfPlumbingShrink

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSelfPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalInteriorSelfPlumbing
open ActualImmersionSelfPairs ActualFiniteTripleExclusion

/-- Actual physical centers, not ordered-pair indices. Shrink ONLY self models
inside separated open sets avoiding the entire EXISTING mixed support. Whole
closed target cells and BOTH-footprint unions are genuinely separated. -/
theorem finiteSelfPlumbingTarget_holds : finiteSelfPlumbingTarget := by
  intro X _ _ _ _ f g hf S K Q hFinite hNo hPointwise
  let : Finite (SelfCenters f S) := hFinite.to_subtype
  choose x y hx hy hxy hfx hfy using (fun q : SelfCenters f S => self_center_representatives q)
  have hPoint (q : SelfCenters f S) : Nonempty (IsolatedSelfPlumbing f S (x q) (y q) q.val) := by
    have h := hPointwise (x q) (hx q) (y q) (hy q) (hxy q) ((hfx q).trans (hfy q).symm)
    simpa only [hfx q] using h
  obtain ⟨V,hOpen,hMem,hDisjoint⟩ :=
    finite_injective_open_separation (fun q : SelfCenters f S => q.val) Subtype.val_injective
  let M := ⋃ p : MixedPairs f g S K, mixedCell (Q.localData p)
  obtain ⟨hComplement,hSelfMem⟩ := existing_mixed_support_complement Q
  choose P _hLeft _hRight _hChart _hRadius hNeighborhood _hSubcell using
    (fun q : SelfCenters f S => selfPlumbingShrinkTarget_holds X f hf S (x q) (y q) q.val
      (Classical.choice (hPoint q)) (V q∩Mᶜ) ((hOpen q).inter hComplement)
      ⟨hMem q,hSelfMem q⟩)
  have hd : Pairwise (fun q q' =>
      Disjoint (P q).localData.neighborhood (P q').localData.neighborhood) := by
    intro q q' hne
    exact (hDisjoint hne).mono (fun _ hz => (hNeighborhood q hz).2.1)
      (fun _ hz => (hNeighborhood q' hz).2.1)
  have hSources (q : SelfCenters f S) :
      MapsTo f (selfFootprints (P q)) (P q).localData.neighborhood := by
    rintro z (hz|hz)
    · exact left_source_mapsTo (P q).localData hz
    · exact right_source_mapsTo (P q).localData hz
  refine ⟨{
    finite_images := hFinite
    leftPoint := x
    rightPoint := y
    left_mem := hx
    right_mem := hy
    source_distinct := hxy
    left_value := hfx
    right_value := hfy
    all_preimages := ?_
    localData := P
    neighborhoods_disjoint := hd
    cells_disjoint := ?_
    source_unions_disjoint := ?_
    avoids_existing_mixed := ?_
    compact_support := isCompact_iUnion (fun q => mixedCell_isCompact (P q).localData) }⟩
  · intro q z hz heq
    exact no_self_triples_two_preimages f S hNo (x q) (y q) (hx q) (hy q) (hxy q)
      ((hfx q).trans (hfy q).symm) z hz (heq.trans (hfx q).symm)
  · intro q q' hne
    exact (hd hne).mono (mixedCell_subset_neighborhood (P q).localData)
      (mixedCell_subset_neighborhood (P q').localData)
  · intro q q' hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact Set.disjoint_left.mp (hd hne) (hSources q hz) (hSources q' hz')
  · intro q
    apply Set.disjoint_left.mpr
    intro z hz hzM
    exact (hNeighborhood q hz).2.2 hzM

end Poincare4D.ActualOriginalFiniteSelfPlumbing
#print axioms Poincare4D.ActualOriginalFiniteSelfPlumbing.finiteSelfPlumbingTarget_holds
