import NativeWhitneyCapClosedCellsLiteral
import IsolatedMixedPlumbingCore
import MixedPlumbingShrink
import ClosedMixedPairCore
import FiniteMixedNeighborhoods
import MixedCellGeometry
import ExteriorIsolation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeWhitneyCapClosedCells
open ManifoldRelativeImmersion (IPlane JFour)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalDiskIsolation (compact_complexLens)
open ActualOriginalIsolatedMixedPlumbing
open ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs

/-- The finite labels are only interior hits, but no other branch of either
whole source may enter a cell. Shrink the actual closed cells after the finite
physical separation, keeping original parameters and the protected compact set. -/
theorem nativeWhitneyCapClosedCellsTarget_holds : nativeWhitneyCapClosedCellsTarget := by
  intro X _ _ _ _ β g R Q hβ hg hQ hFin hInt hCompl hUnique
  let K := closedBall (0 : ℂ) R
  let protectedSet := β '' frontier complexLens ∪ g '' sphere (0 : ℂ) R ∪ Q
  let center := fun p : CapInteriorPairs β g R => β p.val.1
  have hFacts (p : CapInteriorPairs β g R) :=
    hUnique p.val.1 p.property.1 p.val.2 p.property.2.1 p.property.2.2
  have hCenter : Injective center := by
    intro p p' he
    apply Subtype.ext
    apply Prod.ext
    · exact ((hFacts p).2.1 p'.val.1 (interior_subset p'.property.1) he.symm).symm
    · apply Eq.symm
      apply (hFacts p).2.2.1 p'.val.2 p'.property.2.1
      exact p'.property.2.2.symm.trans (he.symm.trans p.property.2.2)
  have hFrontier : IsCompact (frontier complexLens) :=
    compact_complexLens.of_isClosed_subset isClosed_frontier compact_complexLens.isClosed.frontier_subset
  have hProtected : IsClosed protectedSet :=
    (((hFrontier.image hβ.continuous).union
      ((isCompact_sphere (0 : ℂ) R).image hg.continuous)).union hQ).isClosed
  have hAvoid (p : CapInteriorPairs β g R) : center p ∉ protectedSet := by
    rintro ((hF | hR) | hq)
    · obtain ⟨z,hz,he⟩ := hF
      have hzEq := (hFacts p).2.1 z (compact_complexLens.isClosed.frontier_subset hz) he
      exact hz.2 (hzEq ▸ p.property.1)
    · obtain ⟨z,hz,he⟩ := hR
      have hzEq := (hFacts p).2.2.1 z (sphere_subset_closedBall hz)
        (he.trans p.property.2.2)
      have hlt : dist z 0 < R := hzEq ▸ (hFacts p).1
      exact (ne_of_lt hlt) hz
    · exact (hFacts p).2.2.2 hq
  let : Finite (CapInteriorPairs β g R) := hFin.to_subtype
  obtain ⟨U,hU,hMem,hDisj⟩ := finite_injective_open_separation center hCenter
  let V := fun p => U p ∩ protectedSetᶜ
  have hV p : IsOpen (V p) := (hU p).inter hProtected.isOpen_compl
  have hVmem p : center p ∈ V p := ⟨hMem p,hAvoid p⟩
  have hLocal (p : CapInteriorPairs β g R) :
      Nonempty (IsolatedMixedPlumbing β g complexLens K p.val.1 p.val.2 (center p)) := by
    have hyInt : p.val.2 ∈ interior K := mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (isOpen_ball.mem_nhds (hFacts p).1) ball_subset_closedBall)
    have hDiff := nativeComplementaryDifferenceTarget_holds X β g p.val.1 p.val.2
      p.property.2.2.symm (hCompl _ p.property.1 _ p.property.2.1 p.property.2.2.symm)
    exact isolatedMixedPlumbingTarget_holds X β g hβ hg complexLens K compact_complexLens
      (isCompact_closedBall _ _) p.val.1 p.val.2 (center p) rfl p.property.2.2.symm
      p.property.1 hyInt (hInt _ p.property.1) hDiff (hFacts p).2.1
      (fun z hz he => (hFacts p).2.2.1 z hz (he.trans p.property.2.2))
  choose P _hChart _hRadius hPN _hSubcell using
    fun p : CapInteriorPairs β g R => mixedPlumbingShrinkTarget_holds X β g hβ hg
      complexLens K p.val.1 p.val.2 (center p) (Classical.choice (hLocal p))
      (V p) (hV p) (hVmem p)
  have hPD : Pairwise (fun p p' => Disjoint (P p).neighborhood (P p').neighborhood) := by
    intro p p' hne
    exact (hDisj hne).mono (fun _ hz => (hPN p hz).2.1)
      (fun _ hz => (hPN p' hz).2.1)
  have hProtect (p : CapInteriorPairs β g R) : Disjoint (P p).neighborhood protectedSet :=
    disjoint_left.mpr (fun _ hz hq => (hPN p hz).2.2 hq)
  refine ⟨{
    finite_pairs := hFin
    centers_injective := hCenter
    localData := P
    recognition := fun p => Classical.choice (closedMixedPairRecognitionTarget_holds X β g
      complexLens K p.val.1 p.val.2 (center p) (P p))
    neighborhoods_disjoint := hPD
    cells_disjoint := ?_
    left_feet_disjoint := ?_
    right_feet_disjoint := ?_
    neighborhoods_protected := hProtect
    compact_support := isCompact_iUnion (fun p => mixedCell_isCompact (P p))
    support_protected := ?_ }⟩
  · intro p p' hne
    exact (hPD hne).mono (mixedCell_subset_neighborhood (P p)) (mixedCell_subset_neighborhood (P p'))
  · intro p p' hne
    exact disjoint_left.mpr (fun _ hz hz' => disjoint_left.mp (hPD hne)
      (left_source_mapsTo (P p) hz) (left_source_mapsTo (P p') hz'))
  · intro p p' hne
    exact disjoint_left.mpr (fun _ hz hz' => disjoint_left.mp (hPD hne)
      (right_source_mapsTo (P p) hz) (right_source_mapsTo (P p') hz'))
  · apply disjoint_left.mpr
    intro z hz hq
    obtain ⟨p,hp⟩ := mem_iUnion.mp hz
    exact disjoint_left.mp (hProtect p) (mixedCell_subset_neighborhood (P p) hp) hq

end Poincare4D.ActualNativeWhitneyCapClosedCells
#print axioms Poincare4D.ActualNativeWhitneyCapClosedCells.nativeWhitneyCapClosedCellsTarget_holds
