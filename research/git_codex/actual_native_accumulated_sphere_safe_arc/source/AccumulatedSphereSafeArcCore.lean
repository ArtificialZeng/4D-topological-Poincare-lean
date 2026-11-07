import AccumulatedSphereSafeArcTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology unitInterval

namespace Poincare4D.ActualNativeAccumulatedSphereSafeArc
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

/-- Select one actual arc for a surviving mixed pair in an arbitrary finite cumulative room. -/
theorem nativeAccumulatedSphereSafeArcTarget_holds : nativeAccumulatedSphereSafeArcTarget := by
  classical
  intro X ι _ _ _ _ S g R E i j D C β₀ βcur f Ocur Pacc Removed p y t₀
    K d M₀ Mcur Z Bacc Wacc Sfeet Fs
    hSupport hOff hSmooth hRank hCollision hFrontOld hSelfOld hMixedOld hOldData hOldCompl
    hSphereFeetOld hNoSphereMixedTriple hValues hGermBeta hPCompact hOffCap
    hRmSub hRmFinite hLedger hSelected hWSource hTime hExitBall hExitUnique
  have hOldPair : (p,y) ∈ M₀ \ Removed := by
    rw [← hLedger]
    exact hSelected
  have hp : p ∈ interior complexLens := hOldPair.1.1
  have hyK : y ∈ K := hOldPair.1.2.1
  have hOldEq : β₀ p = g y := hOldPair.1.2.2
  obtain ⟨hyBall,hOldCapUnique,hOldLensUnique⟩ := hOldData p hp y hyK hOldEq
  have hZInterior : Z ⊆ interior complexLens := by
    rintro z ⟨a,ha,rfl⟩
    exact (hRmSub ha).1
  have hpAvoidZ : p ∉ Z := by
    rintro ⟨⟨p',y'⟩,hRemoved,he⟩
    change p' = p at he
    subst p'
    have hOther := hRmSub hRemoved
    have hy' : y' = y := hOldCapUnique y' hOther.2.1 (hOther.2.2.symm.trans hOldEq)
    subst y'
    exact hOldPair.2 hRemoved
  have hFeet : Sfeet = {z : ℂ | z ∈ interior complexLens ∧ β₀ z ∈ range S} := by
    ext z
    change (z ∈ interior complexLens ∧ βcur z ∈ range S) ↔
      (z ∈ interior complexLens ∧ β₀ z ∈ range S)
    constructor
    · rintro ⟨hz,hzS⟩
      have he : β₀ z = βcur z := (hValues z (βcur z) (Or.inr hzS)).mp rfl
      exact ⟨hz,he.symm ▸ hzS⟩
    · rintro ⟨hz,hzS⟩
      have he : βcur z = β₀ z := (hValues z (β₀ z) (Or.inr hzS)).mpr rfl
      exact ⟨hz,he.symm ▸ hzS⟩
  have hFsFinite : Fs.Finite := (hRmFinite.image Prod.fst).union (hFeet.symm ▸ hSphereFeetOld)
  have hpFs : p ∉ Fs := by
    rintro (hz | hs)
    · exact hpAvoidZ hz
    · have hpOld : p ∈ {z : ℂ | z ∈ interior complexLens ∧ β₀ z ∈ range S} := hFeet ▸ hs
      exact disjoint_left.mp hNoSphereMixedTriple ⟨p,hp,rfl⟩
        ⟨hpOld.2,⟨y,hyK,hOldEq.symm⟩⟩
  have hMixedExact :
      {a : ℂ × ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ βcur a.1 = g a.2} = M₀ := by
    ext a
    change (a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ βcur a.1 = g a.2) ↔
      (a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ β₀ a.1 = g a.2)
    constructor
    · rintro ⟨ha,haK,he⟩
      exact ⟨ha,haK,(hValues a.1 (g a.2) (Or.inl ⟨a.2,haK,rfl⟩)).mp he⟩
    · rintro ⟨ha,haK,he⟩
      exact ⟨ha,haK,(hValues a.1 (g a.2) (Or.inl ⟨a.2,haK,rfl⟩)).mpr he⟩
  have hSelfExact : selfPairs βcur complexLens = selfPairs β₀ complexLens := by
    ext a
    change (a.1 ∈ complexLens ∧ a.2 ∈ complexLens ∧ a.1 ≠ a.2 ∧ βcur a.1 = βcur a.2) ↔
      (a.1 ∈ complexLens ∧ a.2 ∈ complexLens ∧ a.1 ≠ a.2 ∧ β₀ a.1 = β₀ a.2)
    constructor
    · rintro ⟨ha,hb,hn,he⟩
      exact ⟨ha,hb,hn,(hCollision a.1 ha a.2 hb).mp he⟩
    · rintro ⟨ha,hb,hn,he⟩
      exact ⟨ha,hb,hn,(hCollision a.1 ha a.2 hb).mpr he⟩
  have hUnique (z : ℂ) (hz : z ∈ complexLens) (he : βcur z = βcur p) : z = p :=
    hOldLensUnique z hz ((hCollision z hz p (interior_subset hp)).mp he)
  have hLeftGerm : βcur =ᶠ[𝓝 p] β₀ := hGermBeta p ⟨y,hyK,hOldEq.symm⟩
  have hCurHit : βcur p = g y := hLeftGerm.eq_of_nhds.trans hOldEq
  have hWFibre (q : X) (hq : q ∈ Wacc) (x : ℂ) : f x = q ↔ g x = q := by
    constructor
    · intro hx
      have hxOut : x ∉ Pacc := fun h => hq (Or.inr ⟨x,h,hx⟩)
      exact (hOffCap hxOut).symm.trans hx
    · intro hx
      have hxOut : x ∉ Pacc := fun h => hq (Or.inl ⟨x,h,hx⟩)
      exact (hOffCap hxOut).trans hx
  have hWGerm (q : X) (hq : q ∈ Wacc) (x : ℂ) (hx : g x = q) : f =ᶠ[𝓝 x] g := by
    have hxOut : x ∈ Paccᶜ := fun h => hq (Or.inl ⟨x,h,hx⟩)
    filter_upwards [hPCompact.isClosed.isOpen_compl.mem_nhds hxOut] with z hz
    exact hOffCap hz
  have hCapBridge : g '' K ⊆ f '' K ∪ Bacc := by
    rintro q ⟨x,hx,rfl⟩
    by_cases hxP : x ∈ Pacc
    · exact Or.inr (Or.inl ⟨x,hxP,rfl⟩)
    · exact Or.inl ⟨x,hx,hOffCap hxP⟩
  have hFrontCur (z : ℂ) (hz : z ∈ frontier complexLens) (x : ℂ) (hx : x ∈ complexLens)
      (he : βcur z = βcur x) : z = x := by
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
  have hqFs : q ∉ Fs := by
    rintro (hz | hs)
    · exact hqFront.2 (hZInterior hz)
    · exact hqFront.2 hs.1
  obtain ⟨γ,hEnhanced⟩ := nativeWhitneyPipingArcFiniteAvoidanceTarget_holds X ι S g R E i j D C βcur Ocur
    hSupport hOff hSmooth hRank hFrontCur (hSelfExact.symm ▸ hSelfOld) (hMixedExact.symm ▸ hMixedOld)
    p y t₀ ⟨hp,hyK,hCurHit⟩ hUnique hTime Fs hFsFinite hpFs hqFs
  have hReads := hEnhanced
  obtain ⟨hγ0,hγ1,_,_,_,hγInterior,_,_,_,_,_,hFibre,hStart,hEnd,hCap,hCapImage,hAvoidFs⟩ := hReads
  have hSphereFree : Disjoint ((βcur ∘ γ) '' Icc (0 : ℝ) 1) (range S) := by
    refine disjoint_left.mpr ?_
    rintro v ⟨s,hs,rfl⟩ hv
    change βcur (γ s) ∈ range S at hv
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
  have hγW (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : βcur (γ s) ∈ Wacc := by
    have hγLens : γ s ∈ complexLens := by
      by_cases he : s = 1
      · rw [he,hγ1]
        exact hqLens
      · exact interior_subset (hγInterior s ⟨hs.1,lt_of_le_of_ne hs.2 he⟩)
    have hSource : γ s ∈ complexLens ∩ βcur ⁻¹' Wacc := by
      rw [hWSource]
      exact ⟨hγLens,fun hz => hAvoidFs s hs (Or.inl hz)⟩
    exact hSource.2
  have hTrace : (βcur ∘ γ) '' Icc (0 : ℝ) 1 ⊆ Wacc := by
    rintro _ ⟨s,hs,rfl⟩
    exact hγW s hs
  have hStartNew : βcur (γ 0) = f y :=
    ((hWFibre _ (hγW 0 h0) y).mpr hStart.symm).symm
  have hEndNew : βcur (γ 1) = f (D.Δ t₀) :=
    ((hWFibre _ (hγW 1 h1) (D.Δ t₀)).mpr hEnd.symm).symm
  have hCapRead (q' : X) (hq : q' ∈ Wacc) : q' ∈ f '' K ↔ q' ∈ g '' K := by
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,(hWFibre q' hq x).mp he⟩
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,(hWFibre q' hq x).mpr he⟩
  have hFinalCap (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : βcur (γ s) ∈ f '' K ↔ s = 0 ∨ s = 1 :=
    (hCapRead _ (hγW s hs)).trans (hCap s hs)
  have hFinalCapImage : ((βcur ∘ γ) '' Icc (0 : ℝ) 1) ∩ (f '' K) = {f y,f (D.Δ t₀)} := by
    have hImage : ((βcur ∘ γ) '' Icc (0 : ℝ) 1) ∩ (f '' K) =
        ((βcur ∘ γ) '' Icc (0 : ℝ) 1) ∩ (g '' K) := by
      ext z
      exact and_congr_right (fun hz => hCapRead z (hTrace hz))
    rw [hImage,hCapImage,← hStart,← hEnd,hStartNew,hEndNew]
  have hFinalFibre (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      K ∩ f ⁻¹' {βcur (γ s)} = K ∩ g ⁻¹' {βcur (γ s)} := by
    ext x
    exact and_congr_right (fun _ => hWFibre _ (hγW s hs) x)
  have hFibreStart : K ∩ f ⁻¹' {βcur (γ 0)} = {y} := by
    rw [hFinalFibre 0 h0,hStart]
    ext x
    constructor
    · intro hx
      exact mem_singleton_iff.mpr (hOldCapUnique x hx.1 (mem_singleton_iff.mp hx.2))
    · intro hx
      have he : x = y := mem_singleton_iff.mp hx
      subst x
      exact ⟨hyK,mem_singleton _⟩
  have hFibreEnd : K ∩ f ⁻¹' {βcur (γ 1)} = {D.Δ t₀} := by
    rw [hFinalFibre 1 h1,hEnd]
    ext x
    constructor
    · intro hx
      exact mem_singleton_iff.mpr (hExitUnique x hx.1 (mem_singleton_iff.mp hx.2))
    · intro hx
      have he : x = D.Δ t₀ := mem_singleton_iff.mp hx
      subst x
      exact ⟨ball_subset_closedBall hExitBall,mem_singleton _⟩
  have hyOut : y ∉ Pacc := fun h => hγW 0 h0 (Or.inl ⟨y,h,hStart.symm⟩)
  have hExitOut : D.Δ t₀ ∉ Pacc := fun h => hγW 1 h1 (Or.inl ⟨D.Δ t₀,h,hEnd.symm⟩)
  have hDifferent : y ≠ D.Δ t₀ := by
    intro he
    have hγ1Lens : γ 1 ∈ complexLens := by rw [hγ1]; exact hqLens
    have hSameValue : βcur (γ 1) = βcur (γ 0) :=
      hEnd.trans ((congrArg g he).symm.trans hStart.symm)
    have hSameSource := hFibre 0 h0 (γ 1) hγ1Lens hSameValue
    have hpFront : p ∈ frontier complexLens := by
      rw [← hγ0,← hSameSource,hγ1]
      exact hqFront
    exact hpFront.2 hp
  have hRightGerm : f =ᶠ[𝓝 y] g := hWGerm _ (hγW 0 h0) y hStart.symm
  exact ⟨hyBall,hDifferent,hyOut,hExitOut,hZInterior,hFeet,hFsFinite,hpFs,hqFs,hMixedExact,
    hCapBridge,hWFibre,hWGerm,γ,hEnhanced,hTrace,hSphereFree,hStartNew,hEndNew,hFinalCap,
    hFinalCapImage,hFibreStart,hFibreEnd,
    fun s hs x => hWFibre _ (hγW s hs) x, fun s hs x => hWGerm _ (hγW s hs) x,
    nativeCapFingerSurvivorRightTangentTarget_holds X βcur g f p y hRightGerm
      (complementary_of_cap_hit_germ hLeftGerm (hOldCompl p hp y hyK))⟩

end Poincare4D.ActualNativeAccumulatedSphereSafeArc

#print axioms Poincare4D.ActualNativeAccumulatedSphereSafeArc.nativeAccumulatedSphereSafeArcTarget_holds
