import NativeWhitneyTerminalTubeProtectedTarget
import NativeWhitneyAddedMixedCellFamilyCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyTerminalTubeProtected
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates compact_coordinate_preimage isCompact_lens)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualNativeWhitneySpliceTerminalTube (CorrectedContinuousFrameTube)
open ActualNativeWhitneySmoothSpliceTransport (correctedSpliceDisk)
open ActualNativeWhitneyAddedMixedCellFamily (nativeWhitneyAddedMixedCellFamilyTarget_holds)
open ActualOriginalFiniteMixedPlumbing (mixedCell)

theorem nativeWhitneyCorrectedFrameTubeAvoidCompactTarget_holds :
    nativeWhitneyCorrectedFrameTubeAvoidCompactTarget := by
  intro X ι _ _ _ _ S g R E i j D C w F P K hK hKFrontier
  let d := correctedSpliceDisk C
  let J := planeCoordinates ⁻¹' frontier lens
  let f := P.T.map ∘ P.H
  let B₀ := closure P.W ×ˢ closedBall (0 : ℂ) P.radius
  let Q₀ := P.W ×ˢ ball (0 : ℂ) P.radius
  have hQ₀ : IsOpen Q₀ := P.base_open.prod isOpen_ball
  have hContinuous : ContinuousOn f Q₀ :=
    continuousOn_iff_continuous_domRestrict.mpr P.open_product_embedding.continuous
  let A := Q₀ ∩ f ⁻¹' Kᶜ
  have hA : IsOpen A := hContinuous.isOpen_inter_preimage hQ₀ hK.isClosed.isOpen_compl
  have hJCompact : IsCompact J := compact_coordinate_preimage
    (isCompact_lens.of_isClosed_subset isClosed_frontier isCompact_lens.isClosed.frontier_subset)
  have hJFrontier : J = frontier complexLens := planeCoordinates.toHomeomorph.preimage_frontier lens
  have hJ0 : J ×ˢ ({0} : Set ℂ) ⊆ A := by
    rintro ⟨z,a⟩ hz
    have ha : a = 0 := mem_singleton_iff.mp hz.2
    subst a
    have hzW := P.frontier_in_base hz.1
    refine ⟨⟨hzW,mem_ball_self P.radius_pos⟩,?_⟩
    change P.T.map (P.H (z,0)) ∉ K
    rw [P.zero_exact z (subset_closure hzW)]
    intro hZ
    exact disjoint_left.mp hKFrontier hZ ⟨z,hJFrontier ▸ hz.1,rfl⟩
  obtain ⟨L,M,hL,hM,hJL,h0M,hLM⟩ := generalized_tube_lemma hJCompact
    (isCompact_singleton : IsCompact ({0} : Set ℂ)) hA hJ0
  obtain ⟨W,hW,hJW,hWL,hWCompact⟩ := exists_open_between_and_isCompact_closure hJCompact hL hJL
  obtain ⟨r,hr,hrM⟩ := Metric.mem_nhds_iff.mp (hM.mem_nhds (h0M (mem_singleton 0)))
  let ρ := min r P.radius / 2
  have hMin : 0 < min r P.radius := lt_min hr P.radius_pos
  have hρ : 0 < ρ := half_pos hMin
  have hρr : ρ < r := (half_lt_self hMin).trans_le (min_le_left r P.radius)
  have hρOld : ρ < P.radius := (half_lt_self hMin).trans_le (min_le_right r P.radius)
  let B := closure W ×ˢ closedBall (0 : ℂ) ρ
  let Q := W ×ˢ ball (0 : ℂ) ρ
  have hQ : IsOpen Q := hW.prod isOpen_ball
  have hQB : Q ⊆ B := fun _ hp => ⟨subset_closure hp.1,ball_subset_closedBall hp.2⟩
  have hBA : B ⊆ A := fun _ hp =>
    hLM ⟨hWL hp.1,hrM (closedBall_subset_ball hρr hp.2)⟩
  have hBB₀ : B ⊆ B₀ := fun _ hp =>
    ⟨subset_closure (hBA hp).1.1,ball_subset_closedBall (hBA hp).1.2⟩
  have hOldBase : closure W ⊆ P.W := by
    intro z hz
    have hp : (z,(0 : ℂ)) ∈ B := ⟨hz,mem_closedBall_self hρ.le⟩
    exact (hBA hp).1.1
  let inclusion : Q → Q₀ := fun p => ⟨p.val,(hBA (hQB p.property)).1⟩
  have hInclusion : IsOpenEmbedding inclusion :=
    IsOpenEmbedding.of_comp inclusion hQ₀.isOpenEmbedding_subtypeVal hQ.isOpenEmbedding_subtypeVal
  have hEmbedding : IsOpenEmbedding (fun p : Q => P.T.map (P.H p.val)) :=
    P.open_product_embedding.comp hInclusion
  have hImage : f '' B ⊆ f '' B₀ := image_mono hBB₀
  have hAvoid : Disjoint (f '' B) K := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨p,hp,rfl⟩ hHit
    exact (hBA hp).2 hHit
  let P' : CorrectedContinuousFrameTube C w F := {
    T := P.T
    H := P.H
    U := P.U
    V := P.V
    W := W
    radius := ρ
    exterior_open := P.exterior_open
    protected_open := P.protected_open
    base_open := hW
    frontier_in_base := hJW
    compact_base := hWCompact
    base_inside := fun _ hz => P.base_inside (subset_closure (hOldBase hz))
    radius_pos := hρ
    compact_closed_product := hWCompact.prod (isCompact_closedBall 0 ρ)
    closed_product_source := hBB₀.trans P.closed_product_source
    inside_native := fun _ hp => P.inside_native (hBB₀ hp)
    closed_product_protected := hImage.trans P.closed_product_protected
    closed_product_injective := P.closed_product_injective.mono hBB₀
    open_product_embedding := hEmbedding
    exterior_disjoint := P.exterior_disjoint.mono_left hImage
    zero_exact := fun z hz => P.zero_exact z (subset_closure (hOldBase hz))
    frame_parameter := P.frame_parameter
    vertical_exact := P.vertical_exact }
  exact ⟨P',rfl,rfl,rfl,rfl,hOldBase,hρOld,hAvoid⟩

theorem nativeWhitneyTerminalTubeProtectedTarget_holds :
    nativeWhitneyTerminalTubeProtectedTarget := by
  intro X ι _ _ _ _ S g R E i j D C v hTube hS hRank hg hSphereFinite hGeom d center protectedSet
  obtain ⟨w,F,P,hw,hNonzero,hFrontier,hFirst⟩ := hTube
  obtain ⟨s,h,rooms,cells,hFinite,hInjective,hRooms,hRoomPairs,hCellPairs,hCompact,hProtected⟩ :=
    nativeWhitneyAddedMixedCellFamilyTarget_holds X ι S g R E i j D C hS hRank hg hSphereFinite hGeom
  let K := ⋃ q, mixedCell (cells q).plumbing
  have hAvoidFrontier : Disjoint K (d '' frontier complexLens) :=
    hProtected.mono_right subset_union_left
  obtain ⟨P',hRestriction⟩ := nativeWhitneyCorrectedFrameTubeAvoidCompactTarget_holds
    X ι S g R E i j D C w F P K hCompact hAvoidFrontier
  have hFirst' : terminalTubeFirstRead v P' := by
    intro p
    let z := frontierBase p
    have hv := (P'.vertical_exact z 1).trans (F.first_exact z)
    exact (congrArg (fun a : DiskNormalQuotient d z =>
      (⟨z,a⟩ : NormalTotal d complexLens)) hv).trans (hFrontier p)
  exact ⟨w,F,P,s,h,rooms,cells,P',hw,hNonzero,hFrontier,hFirst,
    hFinite,hInjective,hRooms,hRoomPairs,hCellPairs,hCompact,hProtected,hRestriction,hFirst'⟩

end Poincare4D.ActualNativeWhitneyTerminalTubeProtected
#print axioms Poincare4D.ActualNativeWhitneyTerminalTubeProtected.nativeWhitneyCorrectedFrameTubeAvoidCompactTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyTerminalTubeProtected.nativeWhitneyTerminalTubeProtectedTarget_holds
