import NativeWhitneyPipingSphereArcTarget
import NativeWhitneyPipingArcFiniteAvoidanceCore
import NativeWhitneyAddedClosedMixedCellCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyPipingSphereArc
open WholeWhitneyCollar (lens upper lensUpper)
open CollarFillingInsertion (lens_frontier_iff)
open ActualCollarImmersionBridge (planeCoordinates)
open ManifoldRelativeImmersion (JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualBoundaryTwistStrip (Plane)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand)
open ActualNativeWhitneyPipingCellAvoidance
  (pipingArcAvoidanceRead nativeWhitneyPipingArcFiniteAvoidanceTarget_holds)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyAddedSphereSourceRoom (addedSphereBranch addedSphereSourceParam)
open ActualNativeWhitneyAddedClosedMixedCell (AddedClosedMixedCell correctedMixedDisk)
open ActualOriginalFiniteMixedPlumbing (mixedCell mixedCell_subset_neighborhood mixedCell_isCompact
  mixedPlumbingShrinkTarget_holds)
open ActualOriginalClosedMixedPairs (closedMixedPairRecognitionTarget_holds)

/-- Rebuild the retained original cell record with the smaller actual
closed cell in the same normal-form chart. -/
private theorem shrink_added_closed_cell
    {X ι : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {E : ι ≃ expandedSphereHits S g R} {i j : ι}
    {D : ProtectedOriginalSignedBoundaryData S g R E i j}
    (C : CorrectedOriginalWhitneyData D) (a : Plane) (s : CellBoundary 3)
    (hs : S s = correctedMixedDisk C (lowerTwistFitSource C.δ a)) (V U : Set X)
    (P : AddedClosedMixedCell C a s hs V) (hU : IsOpen U)
    (hc : correctedMixedDisk C (lowerTwistFitSource C.δ a) ∈ U) :
    ∃ P' : AddedClosedMixedCell C a s hs V,
      P'.sphere_room = P.sphere_room ∧
      P'.plumbing.plumbing.normalForm = P.plumbing.plumbing.normalForm ∧
      P'.plumbing.plumbing.radius < P.plumbing.plumbing.radius ∧
      P'.plumbing.neighborhood ⊆ P.plumbing.neighborhood ∩ U ∧
      mixedCell P'.plumbing ⊆ mixedCell P.plumbing := by
  let d := correctedMixedDisk C
  let x := lowerTwistFitSource C.δ a
  let f := addedSphereBranch S s
  let K := closedBall (0 : ℂ) 1
  obtain ⟨N,hChart,hRad,hN,hSub⟩ := mixedPlumbingShrinkTarget_holds X d f
    C.twist.smooth P.sphere_room.branch_smooth complexLens K x 0 (d x) P.plumbing U hU hc
  obtain ⟨J⟩ := closedMixedPairRecognitionTarget_holds X d f complexLens K x 0 (d x) N
  have hRoom : N.neighborhood ⊆ P.sphere_room.room :=
    (hN.trans inter_subset_left).trans P.neighborhood_in_sphere_room
  have hCellRoom : mixedCell N ⊆ P.sphere_room.room :=
    (mixedCell_subset_neighborhood N).trans hRoom
  have hSpherePreimage : S ⁻¹' mixedCell N =
      addedSphereSourceParam s '' closedBall (0 : ℂ) N.plumbing.radius := by
    ext t
    constructor
    · intro ht
      obtain ⟨z,hz,hzt⟩ := P.sphere_room.room_source_exhaustive t (hCellRoom ht)
      have hz' : z ∈ K ∩ f ⁻¹' mixedCell N := by
        refine ⟨ball_subset_closedBall hz,?_⟩
        change S (addedSphereSourceParam s z) ∈ mixedCell N
        rwa [hzt]
      rw [J.right_source_preimage] at hz'
      exact ⟨z,hz',hzt⟩
    · rintro ⟨z,hz,rfl⟩
      have hz' : z ∈ K ∩ f ⁻¹' mixedCell N := by
        rw [J.right_source_preimage]
        exact hz
      exact hz'.2
  have hSphereImage : range S ∩ mixedCell N = f '' K ∩ mixedCell N := by
    ext b
    constructor
    · rintro ⟨⟨t,ht⟩,hb⟩
      obtain ⟨z,hz,hzt⟩ := P.sphere_room.room_source_exhaustive t (ht.symm ▸ hCellRoom hb)
      exact ⟨⟨z,ball_subset_closedBall hz,(congrArg S hzt).trans ht⟩,hb⟩
    · rintro ⟨⟨z,_hz,hzb⟩,hb⟩
      exact ⟨⟨addedSphereSourceParam s z,hzb⟩,hb⟩
  let P' : AddedClosedMixedCell C a s hs V := {
    sphere_room := P.sphere_room
    plumbing := N
    recognition := J
    neighborhood_in_sphere_room := hRoom
    cell_inside := hSub.trans P.cell_inside
    sphere_remainder_disjoint := P.sphere_remainder_disjoint.mono_left hSub
    sphere_original_preimage := hSpherePreimage
    disk_original_preimage := J.left_source_preimage
    sphere_model_image := by
      change N.plumbing.normalForm.chart '' (range S ∩ mixedCell N) = _
      rw [hSphereImage]
      exact J.right_model_image
    disk_model_image := J.left_model_image
    common_image := by
      change (d '' complexLens ∩ range S) ∩ mixedCell N = _
      rw [inter_assoc,hSphereImage,← inter_assoc]
      exact J.common_image }
  exact ⟨P',rfl,hChart,hRad,hN,hSub⟩

theorem nativeWhitneyPipingSphereArcTarget_holds :
    nativeWhitneyPipingSphereArcTarget := by
  intro X ι _ _ _ _ S g R E i j D C β O d cap hits hSupport hOff hSmooth hRank hClean
    hSelf hHits x s h V P Q hFinite hPairwise hDisj hβQ hβPre p y t₀ hPair hUnique ht₀ hSphereFeet hpSphere
  let : Finite (addedSource C.m) := hFinite.to_subtype
  have hCenterFinite : (range x).Finite := finite_range x
  have hCellQ (a : addedSource C.m) {v : X} (hv : v ∈ mixedCell (P a).plumbing) : v ∈ Q :=
    mem_iUnion.mpr ⟨a,hv⟩
  have hCenter (a : addedSource C.m) : x a ∈ complexLens ∧ d (x a) ∈ mixedCell (P a).plumbing := by
    change x a ∈ complexLens ∩ d ⁻¹' mixedCell (P a).plumbing
    rw [(P a).disk_original_preimage]
    exact mem_closedBall_self (P a).plumbing.plumbing.radius_pos.le
  have hCellEq (a : addedSource C.m) (z : ℂ) (hz : z ∈ complexLens) (v : X)
      (hv : v ∈ mixedCell (P a).plumbing) : β z = v ↔ d z = v := by
    constructor
    · intro hβ
      have hzO : z ∈ (closure O)ᶜ := fun ho => hβQ ho (hβ.symm ▸ hCellQ a hv)
      exact (hOff hzO).symm.trans hβ
    · intro hd
      have hFoot : z ∈ closedBall (x a) (P a).plumbing.plumbing.radius := by
        rw [← (P a).disk_original_preimage]
        refine ⟨hz,?_⟩
        change d z ∈ mixedCell (P a).plumbing
        rw [hd]
        exact hv
      have hβ : z ∈ complexLens ∩ β ⁻¹' mixedCell (P a).plumbing := by
        rw [hβPre a]
        exact hFoot
      have hzO : z ∈ (closure O)ᶜ := fun ho => hβQ ho (hCellQ a hβ.2)
      exact (hOff hzO).trans hd
  have hCenterEq (a : addedSource C.m) : β (x a) = d (x a) :=
    (hCellEq a (x a) (hCenter a).1 (d (x a)) (hCenter a).2).mpr rfl
  have hpB : p ∉ range x := by
    rintro ⟨a,ha⟩
    have hpCap : β p ∈ cap := ⟨y,hPair.2.1,hPair.2.2.symm⟩
    have hCenterCap : d (x a) ∈ cap := by
      rw [← hCenterEq a,ha]
      exact hpCap
    exact disjoint_left.mp hDisj (hCellQ a (hCenter a).2) (Or.inr hCenterCap)
  let q := planeCoordinates.symm (upper t₀)
  have hTime : t₀ ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨hl,hu⟩ := ht₀
    unfold originalJetLower at hl
    unfold originalJetUpper at hu
    exact ⟨by linarith [D.etaPos],by linarith [D.etaPos]⟩
  let t : unitInterval := ⟨t₀,hTime.1.le,hTime.2.le⟩
  have hqFrontOld : q ∈ planeCoordinates ⁻¹' frontier lens := by
    change planeCoordinates (planeCoordinates.symm (upper t₀)) ∈ frontier lens
    rw [planeCoordinates.apply_symm_apply]
    exact (lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl)
  have hFrontEq : planeCoordinates ⁻¹' frontier lens = frontier complexLens :=
    planeCoordinates.toHomeomorph.preimage_frontier lens
  have hqFront : q ∈ frontier complexLens := hFrontEq ▸ hqFrontOld
  have hqB : q ∉ range x := by
    rintro ⟨a,ha⟩
    exact disjoint_left.mp hDisj (hCellQ a (hCenter a).2)
      (Or.inl ⟨q,hqFront,(congrArg d ha).symm⟩)
  let sphereFeet : Set ℂ := {z | z ∈ interior complexLens ∧ β z ∈ range S}
  let avoid := range x ∪ sphereFeet
  have hAvoidFinite : avoid.Finite := hCenterFinite.union hSphereFeet
  have hpAvoid : p ∉ avoid := fun h => h.elim hpB (fun hz => hpSphere hz.2)
  have hqAvoid : q ∉ avoid := fun h => h.elim hqB (fun hz => hqFront.2 hz.1)
  obtain ⟨γ,hArcAvoid⟩ := nativeWhitneyPipingArcFiniteAvoidanceTarget_holds
    X ι S g R E i j D C β O hSupport hOff hSmooth hRank hClean hSelf hHits p y t₀ hPair hUnique ht₀
    avoid hAvoidFinite hpAvoid hqAvoid
  obtain ⟨hγ₀,hγ₁,hInj,hSmoothArc,hReg,hInt,hSlopeEq,hSlope,hPhys,hNativeReg,hEmb,hFiber,
    hStart,hEnd,hCapTrace,hCapImage,hAvoid⟩ := hArcAvoid
  have hArc : pipingArcAvoidanceRead D β p y t₀ (range x) γ :=
    ⟨hγ₀,hγ₁,hInj,hSmoothArc,hReg,hInt,hSlopeEq,hSlope,hPhys,hNativeReg,hEmb,hFiber,
      hStart,hEnd,hCapTrace,hCapImage,fun t ht h => hAvoid t ht (Or.inl h)⟩
  let trace := (β ∘ γ) '' Icc (0 : ℝ) 1
  have hSphereFree : Disjoint trace (range S) := by
    refine disjoint_left.mpr ?_
    rintro v ⟨t,ht,rfl⟩ hv
    change β (γ t) ∈ range S at hv
    by_cases hOne : t = 1
    · have hStripTime : t₀ ∈ Ioo (D.η/2) (1-D.η/2) := by
        obtain ⟨hl,hu⟩ := ht₀
        unfold originalJetLower at hl
        unfold originalJetUpper at hu
        exact ⟨by linarith [D.etaPos],by linarith [D.etaPos]⟩
      have hBand : (t₀,0) ∈ edgeBand (originalJetLower D.η) (originalJetUpper D.η) D.δ :=
        ⟨ht₀,neg_lt_zero.mpr D.deltaPos,D.deltaPos⟩
      have hRoom := (D.upperJet.target_and_sheet (t₀,0) hBand).1
      have hUpper : D.Q (t₀,0) = g (D.Δ t₀) := D.upperRegular.axis t₀ hStripTime
      rw [hOne,hEnd,← hUpper] at hv
      exact disjoint_left.mp D.wholeSheetProtection.2 hRoom (Or.inl (Or.inl hv))
    · exact hAvoid t ht (Or.inr ⟨hInt t ⟨ht.1,lt_of_le_of_ne ht.2 hOne⟩,hv⟩)
  have hTraceCompact : IsCompact trace := isCompact_Icc.image hPhys.continuous
  have hCenterTrace (a : addedSource C.m) : d (x a) ∈ traceᶜ := by
    rintro ⟨r,hr,he⟩
    have hxγ : x a = γ r :=
      hFiber r hr (x a) (hCenter a).1 ((hCenterEq a).trans he.symm)
    exact hAvoid r hr (Or.inl ⟨a,hxγ⟩)
  choose P' hSphere hChart hRad hNeigh hSub using fun a : addedSource C.m =>
    shrink_added_closed_cell C a.val (s a) (h a) (V a) traceᶜ (P a)
      hTraceCompact.isClosed.isOpen_compl (hCenterTrace a)
  have hNewPairwise :
      Pairwise (fun a a' => Disjoint (mixedCell (P' a).plumbing) (mixedCell (P' a').plumbing)) := by
    intro a a' hne
    exact (hPairwise hne).mono (hSub a) (hSub a')
  have hNewQSub : (⋃ a, mixedCell (P' a).plumbing) ⊆ Q := by
    intro v hv
    obtain ⟨a,ha⟩ := mem_iUnion.mp hv
    exact hCellQ a (hSub a ha)
  have hNewQDisj : Disjoint (⋃ a, mixedCell (P' a).plumbing) trace := by
    refine disjoint_left.mpr ?_
    intro v hv ht
    obtain ⟨a,ha⟩ := mem_iUnion.mp hv
    exact (hNeigh a (mixedCell_subset_neighborhood (P' a).plumbing ha)).2 ht
  refine ⟨γ,hArc,P',hTraceCompact,?_,hNewPairwise,
    isCompact_iUnion (fun a => mixedCell_isCompact (P' a).plumbing),hNewQSub,hNewQDisj,hSphereFree⟩
  intro a
  refine ⟨hSphere a,hChart a,hRad a,hNeigh a,hSub a,?_,?_⟩
  · rw [← (P' a).disk_original_preimage]
    ext z
    constructor
    · rintro ⟨hz,hc⟩
      refine ⟨hz,?_⟩
      change d z ∈ mixedCell (P' a).plumbing
      rw [(hCellEq a z hz (β z) (hSub a hc)).mp rfl]
      exact hc
    · rintro ⟨hz,hc⟩
      refine ⟨hz,?_⟩
      change β z ∈ mixedCell (P' a).plumbing
      rw [(hCellEq a z hz (d z) (hSub a hc)).mpr rfl]
      exact hc
  · ext v
    constructor
    · rintro ⟨⟨z,hz,he⟩,hv⟩
      exact ⟨⟨z,hz,(hCellEq a z hz v (hSub a hv)).mp he⟩,hv⟩
    · rintro ⟨⟨z,hz,he⟩,hv⟩
      exact ⟨⟨z,hz,(hCellEq a z hz v (hSub a hv)).mpr he⟩,hv⟩

end Poincare4D.ActualNativeWhitneyPipingSphereArc
#print axioms Poincare4D.ActualNativeWhitneyPipingSphereArc.nativeWhitneyPipingSphereArcTarget_holds
