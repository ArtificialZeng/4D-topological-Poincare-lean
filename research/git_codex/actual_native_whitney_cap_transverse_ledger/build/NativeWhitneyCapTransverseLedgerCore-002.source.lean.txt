import NativeWhitneyCapTransverseLedgerLiteral
import NativeWhitneyTwistSelfPairsCore
import OriginalMixedPreparationCore
import OriginalMixedCollaredCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyCapTransverseLedger
open ManifoldRelativeImmersion (IPlane JFour)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalFiniteMixedPlumbing (mixedCell)
open ActualNativeWhitneyTwistSelfPairs (nativeWhitneyTwistSelfPairsTarget_holds)
open ActualOriginalMixedTransversality (compactOriginalPlanesTransverseTarget_holds)
open ActualCollaredFiniteHits (replacement_eq_outside)
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates isCompact_lens)

theorem nativeWhitneyCapTransverseLedgerTarget_holds :
    nativeWhitneyCapTransverseLedgerTarget := by
  intro X ι _ _ _ _ S g R E i j D C hg d x s h V P A O cap Q K hA hO hKO hOI hCap hQ hdQ
  have hLens : IsCompact complexLens := by
    rw [show complexLens = planeCoordinates.symm '' lens by
      ext z
      constructor
      · intro hz
        exact ⟨planeCoordinates z,hz,planeCoordinates.symm_apply_apply z⟩
      · rintro ⟨y,hy,rfl⟩
        change planeCoordinates (planeCoordinates.symm y) ∈ lens
        rwa [planeCoordinates.apply_symm_apply]]
    exact isCompact_lens.image planeCoordinates.symm.continuous
  have hFrontier : IsCompact (frontier complexLens) :=
    hLens.of_isClosed_subset isClosed_frontier hLens.isClosed.frontier_subset
  have hClean : ∀ z ∈ frontier complexLens, ∀ y ∈ complexLens, d z = d y → z = y := by
    intro z hz y hy hEq
    have he : planeCoordinates ⁻¹' frontier lens = frontier complexLens :=
      planeCoordinates.toHomeomorph.preimage_frontier lens
    exact C.twist.whole_boundary_clean z (he.symm ▸ hz) y hy hEq
  obtain ⟨_,_,hSelf,hTrip,_⟩ := nativeWhitneyTwistSelfPairsTarget_holds X ι S g R E i j
    D C.Ψ C.ε C.r C.δ C.V C.m C.original_open_inverse C.exterior_avoid C.twist
  have hOcompact : IsCompact (closure O) :=
    hLens.of_isClosed_subset isClosed_closure (hOI.trans interior_subset)
  let B (b : Bool) : Set ℂ := b.rec (closure O ∩ closure A) (closure O)
  let T (b : Bool) : Set X := b.rec capᶜ Qᶜ
  have hB : ∀ b, IsCompact (B b) := fun
    | false => hOcompact.inter_right isClosed_closure
    | true => hOcompact
  have hCapCompact : IsCompact cap := (isCompact_closedBall _ _).image hg.continuous
  have hT : ∀ b, IsOpen (T b) := fun
    | false => hCapCompact.isClosed.isOpen_compl
    | true => hQ.isClosed.isOpen_compl
  have hdBT : ∀ b, MapsTo d (B b) (T b) := fun
    | false => fun z hz => hCap z ⟨hz.2,hOI hz.1⟩
    | true => hdQ
  obtain ⟨β,hβ,hRank,hInterior,hβSelf,hβTrip,hβClean,hRel,hPlane,hCompl,hPairs,_hHits,hβBT⟩ :=
    compactOriginalPlanesTransverseTarget_holds X Unit Bool (fun _ => g)
      (fun _ => closedBall (0 : ℂ) R) d (fun _ => hg) (fun _ => isCompact_closedBall _ _)
      C.twist.smooth complexLens K O (frontier complexLens) B T hLens (hLens.diff hA)
      sdiff_subset hKO hO hFrontier hLens.isClosed.frontier_subset C.twist.rank
      (C.twist.homotopy_interior 1) hSelf hTrip hClean hB hT hdBT
  have hOutside : EqOn β d (closure O)ᶜ := fun _ hz =>
    replacement_eq_outside hRel (fun hzo => hz (subset_closure hzo))
  have hβQ : MapsTo β (closure O) Qᶜ := hβBT true
  have hβA : MapsTo β (closure O ∩ closure A) capᶜ := hβBT false
  have hHit (z : ℂ) (hz : z ∈ interior complexLens) (hc : β z ∈ cap) : z ∈ K := by
    refine ⟨interior_subset hz,?_⟩
    intro hzA
    by_cases hzO : z ∈ closure O
    · exact hβA ⟨hzO,subset_closure hzA⟩ hc
    · rw [hOutside hzO] at hc
      exact hCap z ⟨subset_closure hzA,hz⟩ hc
  have hOldCell (q : _) {z : ℂ} (hz : d z ∈ mixedCell (P q).plumbing) :
      z ∉ closure O := fun ho => hdQ ho (mem_iUnion.mpr ⟨q,hz⟩)
  have hNewCell (q : _) {z : ℂ} (hz : β z ∈ mixedCell (P q).plumbing) :
      z ∉ closure O := fun ho => hβQ ho (mem_iUnion.mpr ⟨q,hz⟩)
  refine ⟨β,hβ,hRank,hInterior,hβSelf,hβTrip,hβClean,hRel,hOutside,hβQ,?_,hHit,?_,?_,?_⟩
  · intro q
    constructor
    · rw [← (P q).disk_original_preimage]
      ext z
      constructor
      · rintro ⟨hz,hcell⟩
        refine ⟨hz,?_⟩
        change β z ∈ mixedCell (P q).plumbing at hcell
        change d z ∈ mixedCell (P q).plumbing
        rwa [hOutside (hNewCell q hcell)] at hcell
      · rintro ⟨hz,hcell⟩
        refine ⟨hz,?_⟩
        change β z ∈ mixedCell (P q).plumbing
        rw [hOutside (hOldCell q hcell)]
        exact hcell
    · ext p
      constructor
      · rintro ⟨⟨z,hz,rfl⟩,hc⟩
        exact ⟨⟨z,hz,(hOutside (hNewCell q hc)).symm⟩,hc⟩
      · rintro ⟨⟨z,hz,rfl⟩,hc⟩
        exact ⟨⟨z,hz,hOutside (hOldCell q hc)⟩,hc⟩
  · intro p hp heq
    exact hPlane () p ⟨hHit p.1 hp.1 ⟨p.2,hp.2,heq.symm⟩,hp.2⟩ heq
  · intro z hz y hy heq
    exact hCompl () z (hHit z hz ⟨y,hy,heq⟩) y hy heq
  · apply (hPairs ()).subset
    rintro p ⟨hz,hy,heq⟩
    exact ⟨hHit p.1 hz ⟨p.2,hy,heq.symm⟩,hy,heq⟩

end Poincare4D.ActualNativeWhitneyCapTransverseLedger
#print axioms Poincare4D.ActualNativeWhitneyCapTransverseLedger.nativeWhitneyCapTransverseLedgerTarget_holds
