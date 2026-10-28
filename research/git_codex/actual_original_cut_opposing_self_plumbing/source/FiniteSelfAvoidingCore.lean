import CutOpposingSelfTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalCutOpposingSelfPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalFiniteSelfPlumbing ActualOriginalInteriorSelfPlumbing

/-- Reuse the genuine finite self-family generator through an INTERNAL empty
second source, then shrink its actual self models away from the compact obstacle.
The output has real physical self-image indices and no auxiliary mixed Q. -/
theorem finiteSelfAvoidingAtlasTarget_holds : finiteSelfAvoidingAtlasTarget := by
  intro X _ _ _ _ f hf S M hM hFinite hNo hPointwise hAvoid
  have hEmpty : {p : ℂ × ℂ | p.1∈S ∧ p.2∈(∅ : Set ℂ) ∧ f p.1=f p.2}.Finite := by
    simp
  have hInj : Injective (fun p : MixedPairs f f S ∅ => f p.val.1) := by
    intro p
    exact False.elim p.property.2.1
  have hIso : ∀ p : MixedPairs f f S ∅,
      Nonempty (IsolatedMixedPlumbing f f S ∅ p.val.1 p.val.2 (f p.val.1)) := by
    intro p
    exact False.elim p.property.2.1
  obtain ⟨Qe⟩ := finiteMixedPlumbingTarget_holds X f f hf hf S ∅ hEmpty hInj hIso
  obtain ⟨R0⟩ := finiteSelfPlumbingTarget_holds X f f hf S ∅ Qe hFinite hNo hPointwise
  let : Finite (SelfCenters f S) := hFinite.to_subtype
  have hCenter (q : SelfCenters f S) : q.val∈Mᶜ :=
    fun hz => Set.disjoint_left.mp hAvoid q.property hz
  choose P _hLeft _hRight _hChart _hRadius hNeighborhood _hSubcell using
    (fun q : SelfCenters f S => selfPlumbingShrinkTarget_holds X f hf S
      (R0.leftPoint q) (R0.rightPoint q) q.val (R0.localData q)
      Mᶜ hM.isClosed.isOpen_compl (hCenter q))
  have hd : Pairwise (fun q q' =>
      Disjoint (P q).localData.neighborhood (P q').localData.neighborhood) := by
    intro q q' hne
    exact (R0.neighborhoods_disjoint hne).mono (fun _ hz => (hNeighborhood q hz).1)
      (fun _ hz => (hNeighborhood q' hz).1)
  have hSources (q : SelfCenters f S) :
      MapsTo f (selfFootprints (P q)) (P q).localData.neighborhood := by
    rintro z (hz|hz)
    · exact left_source_mapsTo (P q).localData hz
    · exact right_source_mapsTo (P q).localData hz
  refine ⟨{
    finite_images := hFinite
    leftPoint := R0.leftPoint
    rightPoint := R0.rightPoint
    left_mem := R0.left_mem
    right_mem := R0.right_mem
    source_distinct := R0.source_distinct
    left_value := R0.left_value
    right_value := R0.right_value
    all_preimages := R0.all_preimages
    localData := P
    neighborhoods_disjoint := hd
    cells_disjoint := ?_
    source_unions_disjoint := ?_
    avoids_obstacle := ?_
    compact_support := isCompact_iUnion (fun q => mixedCell_isCompact (P q).localData) }⟩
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
    exact (hNeighborhood q hz).2 hzM

end Poincare4D.ActualOriginalCutOpposingSelfPlumbing
#print axioms Poincare4D.ActualOriginalCutOpposingSelfPlumbing.finiteSelfAvoidingAtlasTarget_holds
