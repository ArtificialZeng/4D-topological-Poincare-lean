import OriginalQtCapFingerFreshArcTarget
import NativeWhitneyPipingArcFiniteAvoidanceCore
import NativeCapFingerSurvivorRoomCore
import OriginalQtProtectedCapFingerComplementary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology unitInterval

namespace Poincare4D.ActualOriginalQtCapFingerSphereQtWindow
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open WholeWhitneyCollar (lens lensUpper upper)
open CollarFillingInsertion (lens_frontier_iff)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand)
open ActualNativeWhitneyPipingCellAvoidance
  (pipingArcAvoidanceRead nativeWhitneyPipingArcFiniteAvoidanceTarget_holds)
open ActualOriginalQtProtectedCapFinger (complementary_of_cap_hit_germ)
open ActualNativeCapFingerSurvivorRoom (nativeCapFingerSurvivorRightTangentTarget_holds)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualImmersionSelfPairs (selfPairs tangentTransport)

/-- Choose one fresh arc for the surviving pair, avoiding the marked sphere and preserving the full current cap read. -/
theorem sphere_safe_fresh_piping_arc_of_punctured_room
    (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j) (C : CorrectedOriginalWhitneyData D)
    (β βc : ℂ → X) (G : ℝ → ℂ → X) (Ocur : Set ℂ)
    (pRemoved yRemoved : ℂ) (t₀ : ℝ) (W : Set X) (pNext yNext : ℂ)
    (hSupport : closure Ocur ⊆ interior complexLens)
    (hOff : EqOn βc (lowerTwistActualDisk D.β C.Ψ C.δ C.m) (closure Ocur)ᶜ)
    (hSmooth : ContMDiff IPlane JFour ∞ βc)
    (hRank : ∀ z ∈ complexLens, Injective (mfderiv IPlane JFour βc z))
    (hCollision : ∀ z ∈ complexLens, ∀ x ∈ complexLens, βc z = βc x ↔ β z = β x)
    (hFrontOld : ∀ z ∈ frontier complexLens, ∀ x ∈ complexLens, β z = β x → z = x)
    (hSelfCur : (selfPairs βc complexLens).Finite)
    (hMixedCurOldCap : {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧
      q.2 ∈ closedBall (0 : ℂ) R ∧ βc q.1 = g q.2}.Finite)
    (hMixedOldData : ∀ z ∈ interior complexLens, ∀ x ∈ closedBall (0 : ℂ) R, β z = g x →
      x ∈ ball (0 : ℂ) R ∧
      closedBall (0 : ℂ) R ∩ g ⁻¹' {β z} = {x} ∧ complexLens ∩ β ⁻¹' {g x} = {z} ∧
      ∀ h : g x = β z, IsCompl (mfderiv IPlane JFour β z).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g x)).range))
    (hpRemoved : pRemoved ∈ interior complexLens)
    (hOldRemove : ∀ x ∈ closedBall (0 : ℂ) R, g x = g yRemoved → x = yRemoved)
    (hRemovedHit : β pRemoved = g yRemoved)
    (hDelete : {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ closedBall (0 : ℂ) R ∧
        βc q.1 = G 1 q.2} =
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ closedBall (0 : ℂ) R ∧
        β q.1 = g q.2} \ {(pRemoved,yRemoved)})
    (hGermBeta : ∀ z, β z ∈ g '' closedBall (0 : ℂ) R → βc =ᶠ[𝓝 z] β)
    (hTime : t₀ ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η))
    (hExit : D.Δ t₀ ∈ closedBall (0 : ℂ) R)
    (hExitUnique : ∀ z ∈ closedBall (0 : ℂ) R, g z = g (D.Δ t₀) → z = D.Δ t₀)
    (hWSource : complexLens ∩ βc ⁻¹' W = complexLens \ {pRemoved})
    (hWFibre : ∀ q ∈ W, ∀ x : ℂ, G 1 x = q ↔ g x = q)
    (hWGerm : ∀ q ∈ W, ∀ x : ℂ, g x = q → ∀ t : ℝ, G t =ᶠ[𝓝 x] g)
    (hpNext : pNext ∈ interior complexLens) (hyNext : yNext ∈ closedBall (0 : ℂ) R)
    (hNextEq : βc pNext = G 1 yNext)
    (hSphereFeetOld : {z : ℂ | z ∈ interior complexLens ∧ β z ∈ range S}.Finite)
    (hNoSphereMixedTriple : Disjoint (β '' interior complexLens) (range S ∩ (g '' closedBall (0 : ℂ) R)))
    (hSphereFibre : ∀ z q, q ∈ range S → (βc z = q ↔ β z = q)) :
    let K := closedBall (0 : ℂ) R
    let Sfeet := {z : ℂ | z ∈ interior complexLens ∧ βc z ∈ range S}
    let Fs := {pRemoved} ∪ Sfeet
    yNext ∈ ball (0 : ℂ) R ∧
    ∃ γNext : ℝ → ℂ,
      pipingArcAvoidanceRead D βc pNext yNext t₀ {pRemoved} γNext ∧
      (βc ∘ γNext) '' Icc (0 : ℝ) 1 ⊆ W ∧
      βc (γNext 0) = G 1 yNext ∧
      βc (γNext 1) = G 1 (D.Δ t₀) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, βc (γNext t) ∈ (G 1) '' K ↔ t = 0 ∨ t = 1) ∧
      ((βc ∘ γNext) '' Icc (0 : ℝ) 1) ∩ ((G 1) '' K) = {G 1 yNext, G 1 (D.Δ t₀)} ∧
      K ∩ (G 1) ⁻¹' {βc (γNext 0)} = {yNext} ∧
      K ∩ (G 1) ⁻¹' {βc (γNext 1)} = {D.Δ t₀} ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, G 1 x = βc (γNext t) ↔ g x = βc (γNext t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, g x = βc (γNext t) → ∀ s : ℝ, (G s) =ᶠ[𝓝 x] g) ∧
      (∀ h : G 1 yNext = βc pNext,
        IsCompl (mfderiv IPlane JFour βc pNext).range
          (((tangentTransport h).toContinuousLinearMap.comp
            (mfderiv IPlane JFour (G 1) yNext)).range)) ∧
      Sfeet = {z : ℂ | z ∈ interior complexLens ∧ β z ∈ range S} ∧
      Fs.Finite ∧
      pipingArcAvoidanceRead D βc pNext yNext t₀ Fs γNext ∧
      Disjoint ((βc ∘ γNext) '' Icc (0 : ℝ) 1) (range S) := by
  intro K Sfeet Fs
  have hFeet : Sfeet = {z : ℂ | z ∈ interior complexLens ∧ β z ∈ range S} := by
    ext z
    change (z ∈ interior complexLens ∧ βc z ∈ range S) ↔
      (z ∈ interior complexLens ∧ β z ∈ range S)
    constructor
    · rintro ⟨hz,hzS⟩
      have he : β z = βc z := (hSphereFibre z (βc z) hzS).mp rfl
      exact ⟨hz,he.symm ▸ hzS⟩
    · rintro ⟨hz,hzS⟩
      have he : βc z = β z := (hSphereFibre z (β z) hzS).mpr rfl
      exact ⟨hz,he.symm ▸ hzS⟩
  have hFsFinite : Fs.Finite := (finite_singleton pRemoved).union (hFeet.symm ▸ hSphereFeetOld)
  have hOldPair : (pNext,yNext) ∈ {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧
      q.2 ∈ K ∧ β q.1 = g q.2} \ {(pRemoved,yRemoved)} := by
    rw [← hDelete]
    exact ⟨hpNext,hyNext,hNextEq⟩
  have hOldEq : β pNext = g yNext := hOldPair.1.2.2
  obtain ⟨hyBall,hOldCapFibre,hOldLensFibre,hOldTangent⟩ := hMixedOldData pNext hpNext yNext hyNext hOldEq
  have hpAvoid : pNext ∉ ({pRemoved} : Set ℂ) := by
    intro hpEq
    have hpp : pNext = pRemoved := mem_singleton_iff.mp hpEq
    have hyy : yNext = yRemoved := hOldRemove yNext hyNext (hOldEq.symm.trans (hpp ▸ hRemovedHit))
    exact hOldPair.2 (mem_singleton_iff.mpr (Prod.ext hpp hyy))
  have hLeftGerm : βc =ᶠ[𝓝 pNext] β := hGermBeta pNext ⟨yNext,hyNext,hOldEq.symm⟩
  have hCurHit : βc pNext = g yNext := hLeftGerm.eq_of_nhds.trans hOldEq
  have hUnique (z : ℂ) (hz : z ∈ complexLens) (he : βc z = βc pNext) : z = pNext := by
    have hf : z ∈ complexLens ∩ β ⁻¹' {g yNext} :=
      ⟨hz,mem_singleton_iff.mpr (((hCollision z hz pNext (interior_subset hpNext)).mp he).trans hOldEq)⟩
    rwa [hOldLensFibre,mem_singleton_iff] at hf
  have hFrontCur (z : ℂ) (hz : z ∈ frontier complexLens) (x : ℂ) (hx : x ∈ complexLens)
      (he : βc z = βc x) : z = x := by
    have hClosed : IsClosed complexLens := ActualOriginalDiskIsolation.compact_complexLens.isClosed
    have hzLens : z ∈ complexLens := by
      have hzClosure : z ∈ closure complexLens := hz.1
      rwa [hClosed.closure_eq] at hzClosure
    exact hFrontOld z hz x hx ((hCollision z hzLens x hx).mp he)
  have hTimeUnit : t₀ ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨hl,hu⟩ := hTime
    unfold originalJetLower at hl
    unfold originalJetUpper at hu
    exact ⟨by linarith [D.etaPos],by linarith [D.etaPos]⟩
  let t : unitInterval := ⟨t₀,hTimeUnit.1.le,hTimeUnit.2.le⟩
  let q := planeCoordinates.symm (upper t₀)
  have hqPlane : planeCoordinates q = upper t₀ := planeCoordinates.apply_symm_apply _
  have hqFrontPlane : q ∈ planeCoordinates ⁻¹' frontier lens := by
    change planeCoordinates q ∈ frontier lens
    rw [hqPlane]
    exact (lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl)
  have hFrontEq : planeCoordinates ⁻¹' frontier lens = frontier complexLens :=
    planeCoordinates.toHomeomorph.preimage_frontier lens
  have hqFront : q ∈ frontier complexLens := hFrontEq ▸ hqFrontPlane
  have hqLens : q ∈ complexLens := by
    change planeCoordinates q ∈ lens
    rw [hqPlane]
    exact (lensUpper t).property
  have hqAvoid : q ∉ ({pRemoved} : Set ℂ) := by
    intro he
    exact hqFront.2 ((mem_singleton_iff.mp he).symm ▸ hpRemoved)
  have hpFs : pNext ∉ Fs := by
    rintro (hp | hp)
    · exact hpAvoid hp
    · have hpOld : pNext ∈ {z : ℂ | z ∈ interior complexLens ∧ β z ∈ range S} := hFeet ▸ hp
      exact disjoint_left.mp hNoSphereMixedTriple ⟨pNext,hpNext,rfl⟩
        ⟨hpOld.2,⟨yNext,hyNext,hOldEq.symm⟩⟩
  have hqFs : q ∉ Fs := by
    rintro (hq | hq)
    · exact hqAvoid hq
    · exact hqFront.2 hq.1
  obtain ⟨γ,hEnhanced⟩ := nativeWhitneyPipingArcFiniteAvoidanceTarget_holds X ι S g R E i j D C βc Ocur
    hSupport hOff hSmooth hRank hFrontCur hSelfCur hMixedCurOldCap pNext yNext t₀
    ⟨hpNext,hyNext,hCurHit⟩ hUnique hTime Fs hFsFinite hpFs hqFs
  have hReads := hEnhanced
  obtain ⟨hγ0,hγ1,hInj,hSmoothArc,hReg,hγInterior,hSlopeEq,hSlope,hPhys,hNativeReg,
    hEmb,hFibre,hStart,hEnd,hCap,hCapImage,hAvoidFs⟩ := hReads
  have hAvoid (t : ℝ) (ht : t ∈ Icc 0 1) : γ t ∉ ({pRemoved} : Set ℂ) :=
    fun htP => hAvoidFs t ht (Or.inl htP)
  have hArc : pipingArcAvoidanceRead D βc pNext yNext t₀ {pRemoved} γ :=
    ⟨hγ0,hγ1,hInj,hSmoothArc,hReg,hγInterior,hSlopeEq,hSlope,hPhys,hNativeReg,
      hEmb,hFibre,hStart,hEnd,hCap,hCapImage,hAvoid⟩
  have hSphereFree : Disjoint ((βc ∘ γ) '' Icc (0 : ℝ) 1) (range S) := by
    refine disjoint_left.mpr ?_
    rintro v ⟨s,hs,rfl⟩ hv
    change βc (γ s) ∈ range S at hv
    by_cases hOne : s = 1
    · have hStripTime : t₀ ∈ Ioo (D.η/2) (1-D.η/2) := by
        obtain ⟨hl,hu⟩ := hTime
        unfold originalJetLower at hl
        unfold originalJetUpper at hu
        exact ⟨by linarith [D.etaPos],by linarith [D.etaPos]⟩
      have hBand : (t₀,0) ∈ edgeBand (originalJetLower D.η) (originalJetUpper D.η) D.δ :=
        ⟨hTime,neg_lt_zero.mpr D.deltaPos,D.deltaPos⟩
      have hRoom := (D.upperJet.target_and_sheet (t₀,0) hBand).1
      have hUpper : D.Q (t₀,0) = g (D.Δ t₀) := D.upperRegular.axis t₀ hStripTime
      rw [hOne,hEnd,← hUpper] at hv
      exact disjoint_left.mp D.wholeSheetProtection.2 hRoom (Or.inl (Or.inl hv))
    · exact hAvoidFs s hs (Or.inr ⟨hγInterior s ⟨hs.1,lt_of_le_of_ne hs.2 hOne⟩,hv⟩)
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hγW (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : βc (γ s) ∈ W := by
    have hγLens : γ s ∈ complexLens := by
      by_cases he : s = 1
      · rw [he,hγ1]
        exact hqLens
      · exact interior_subset (hγInterior s ⟨hs.1,lt_of_le_of_ne hs.2 he⟩)
    have hSource : γ s ∈ complexLens ∩ βc ⁻¹' W := by
      rw [hWSource]
      exact ⟨hγLens,hAvoid s hs⟩
    exact hSource.2
  have hTrace : (βc ∘ γ) '' Icc (0 : ℝ) 1 ⊆ W := by
    rintro _ ⟨s,hs,rfl⟩
    exact hγW s hs
  have hStartNew : βc (γ 0) = G 1 yNext :=
    ((hWFibre _ (hγW 0 h0) yNext).mpr hStart.symm).symm
  have hEndNew : βc (γ 1) = G 1 (D.Δ t₀) :=
    ((hWFibre _ (hγW 1 h1) (D.Δ t₀)).mpr hEnd.symm).symm
  have hCapRead (q' : X) (hq : q' ∈ W) : q' ∈ (G 1) '' K ↔ q' ∈ g '' K := by
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,(hWFibre q' hq x).mp he⟩
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,(hWFibre q' hq x).mpr he⟩
  have hFinalCap (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : βc (γ s) ∈ (G 1) '' K ↔ s = 0 ∨ s = 1 :=
    (hCapRead _ (hγW s hs)).trans (hCap s hs)
  have hFinalCapImage : ((βc ∘ γ) '' Icc (0 : ℝ) 1) ∩ ((G 1) '' K) = {G 1 yNext,G 1 (D.Δ t₀)} := by
    have hImage : ((βc ∘ γ) '' Icc (0 : ℝ) 1) ∩ ((G 1) '' K) =
        ((βc ∘ γ) '' Icc (0 : ℝ) 1) ∩ (g '' K) := by
      ext z
      exact and_congr_right (fun hz => hCapRead z (hTrace hz))
    rw [hImage,hCapImage,← hStart,← hEnd,hStartNew,hEndNew]
  have hFinalFibre (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      K ∩ (G 1) ⁻¹' {βc (γ s)} = K ∩ g ⁻¹' {βc (γ s)} := by
    ext x
    exact and_congr_right (fun _ => hWFibre _ (hγW s hs) x)
  have hFibreStart : K ∩ (G 1) ⁻¹' {βc (γ 0)} = {yNext} := by
    rw [hFinalFibre 0 h0,hStart,← hOldEq]
    exact hOldCapFibre
  have hFibreEnd : K ∩ (G 1) ⁻¹' {βc (γ 1)} = {D.Δ t₀} := by
    rw [hFinalFibre 1 h1,hEnd]
    ext x
    constructor
    · intro hx
      exact mem_singleton_iff.mpr (hExitUnique x hx.1 (mem_singleton_iff.mp hx.2))
    · intro hx
      have he : x = D.Δ t₀ := mem_singleton_iff.mp hx
      subst x
      exact ⟨hExit,mem_singleton _⟩
  have hRightGerm : (G 1) =ᶠ[𝓝 yNext] g := hWGerm _ (hγW 0 h0) yNext hStart.symm 1
  exact ⟨hyBall,γ,hArc,hTrace,hStartNew,hEndNew,hFinalCap,hFinalCapImage,hFibreStart,hFibreEnd,
    fun s hs x => hWFibre _ (hγW s hs) x, fun s hs x => hWGerm _ (hγW s hs) x,
    nativeCapFingerSurvivorRightTangentTarget_holds X βc g (G 1) pNext yNext hRightGerm
      (complementary_of_cap_hit_germ hLeftGerm hOldTangent),
    hFeet,hFsFinite,hEnhanced,hSphereFree⟩

end Poincare4D.ActualOriginalQtCapFingerSphereQtWindow

#print axioms Poincare4D.ActualOriginalQtCapFingerSphereQtWindow.sphere_safe_fresh_piping_arc_of_punctured_room
