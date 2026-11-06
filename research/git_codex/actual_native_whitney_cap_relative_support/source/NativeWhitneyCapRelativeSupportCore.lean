import NativeWhitneyCapRelativeSupportCorner
import ExteriorIsolation

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyCapRelativeSupport
open WholeWhitneyCollar (Plane lens diam upper lensDiam lensUpper)
open ManifoldRelativeImmersion (JFour)
open CollarFillingInsertion (lens_frontier_iff frontier_lens_edges)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyGlobalIntegerTwist
  (lowerTwistActualDisk lowerTwistActualSupport lowerTwistActualDomain)
open ActualNativeWhitneyLensSeamCoordinates
  (seamEdgeChart nativeWhitneyLensSeamCoordinatesTarget_holds)
open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm originalPureEndpointBranch)
open ActualNativeWhitneyOriginalPairCollarJets
  (originalJetLower originalJetUpper originalPureLeftEnd originalPureRightStart)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand)
open ActualNativeWhitneyCollarPaste (nativeEdgeStrip nativeEdgePatch)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalDiskIsolation (compact_complexLens)

variable {X ι : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
  {E : ι ≃ expandedSphereHits S g R} {i j : ι}

/-- The lower tube excludes the entire cap, and the upper tube meets that
same entire cap only on the zero transverse strip coordinate. -/
theorem original_middle_cap_avoidance
    (D : ProtectedOriginalSignedBoundaryData S g R E i j) (side : Bool) (t : ℝ)
    (ht : t ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η)) :
    ∀ᶠ q : Plane in 𝓝 (t,0),
      seamEdgeChart side q ∈ interior lens →
      D.β (planeCoordinates.symm (seamEdgeChart side q)) ∉ g '' closedBall (0 : ℂ) R := by
  obtain ⟨hs,hInv,hAxis⟩ := nativeWhitneyLensSeamCoordinatesTarget_holds.1 side
  have ht01 : t ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨hL,hR⟩ := ht
    unfold originalJetLower at hL
    unfold originalJetUpper at hR
    exact ⟨by linarith [D.etaPos],by linarith [D.etaPos]⟩
  have hFront : seamEdgeChart side (t,0) ∈ frontier lens := by
    rw [hAxis t]
    cases side
    · exact (lens_frontier_iff (lensDiam ⟨t,ht01⟩)).mpr (Or.inl rfl)
    · exact (lens_frontier_iff (lensUpper ⟨t,ht01⟩)).mpr (Or.inr rfl)
  have hBand : (t,0) ∈ edgeBand (originalJetLower D.η) (originalJetUpper D.η) D.δ :=
    ⟨ht,neg_lt_zero.mpr D.deltaPos,D.deltaPos⟩
  have hBandOpen : IsOpen (edgeBand (originalJetLower D.η) (originalJetUpper D.η) D.δ) :=
    isOpen_Ioo.prod isOpen_Ioo
  have hKOpen : IsOpen (seamEdgeChart side ⁻¹' interior D.K) :=
    isOpen_interior.preimage hs.continuous
  filter_upwards [hBandOpen.mem_nhds hBand,hKOpen.mem_nhds (D.frontierK hFront)] with q hq hqK
  intro hInterior hCap
  have hStrip : q ∈ nativeEdgeStrip D.η D.δ := by
    obtain ⟨hL,hR⟩ := hq.1
    unfold originalJetLower at hL
    unfold originalJetUpper at hR
    exact ⟨⟨by linarith [D.etaPos],by linarith [D.etaPos]⟩,hq.2⟩
  have hRead := D.protectedRead _ (interior_subset hqK)
  cases side
  · have hEq : D.β (planeCoordinates.symm (seamEdgeChart false q)) = D.P q :=
      hRead.trans ((D.lowerCollar ⟨q,hStrip,rfl⟩).trans (congrArg D.P (hInv q)))
    exact disjoint_left.mp D.wholeSheetProtection.1
      (D.lowerJet.target_and_sheet q hq).1 (Or.inl (hEq ▸ hCap))
  · have hEq : D.β (planeCoordinates.symm (seamEdgeChart true q)) = D.Q q :=
      hRead.trans ((D.upperCollar ⟨q,hStrip,rfl⟩).trans (congrArg D.Q (hInv q)))
    have hZero := (D.upperJet.target_and_sheet q hq).2.mp (hEq ▸ hCap)
    let z := seamEdgeChart true q
    have hAxisEq : z.2 = z.1 * (1-z.1) := by simp [z,seamEdgeChart,hZero]
    exact ((lens_frontier_iff ⟨z,interior_subset hInterior⟩).mpr (Or.inr hAxisEq)).2 hInterior

private theorem original_edge_cap_avoidance
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (h₀ : ∀ side : Bool, EndpointCornerDiskGerm D.G₀ D.β side D.η)
    (h₁ : ∀ side : Bool, EndpointCornerDiskGerm D.G₁ D.β side D.η)
    (side : Bool) (t : unitInterval) :
    ∀ᶠ z : Plane in 𝓝 (seamEdgeChart side (t.val,0)),
      z ∈ interior lens →
      D.β (planeCoordinates.symm z) ∉ g '' closedBall (0 : ℂ) R := by
  have hStrip : ∀ᶠ q : Plane in 𝓝 (t.val,0),
      seamEdgeChart side q ∈ interior lens →
      D.β (planeCoordinates.symm (seamEdgeChart side q)) ∉ g '' closedBall (0 : ℂ) R := by
    by_cases hLeft : t.val < originalPureLeftEnd D.η
    · exact original_corner_cap_avoidance D false side D.G₀ (h₀ side) t.val
        (show t.val ∈ originalPureEndpointBranch false D.η from ⟨t.property,hLeft⟩)
    by_cases hRight : originalPureRightStart D.η < t.val
    · exact original_corner_cap_avoidance D true side D.G₁ (h₁ side) t.val
        (show t.val ∈ originalPureEndpointBranch true D.η from ⟨t.property,hRight⟩)
    apply original_middle_cap_avoidance D side t.val
    have hL := le_of_not_gt hLeft
    have hR := le_of_not_gt hRight
    unfold originalPureLeftEnd at hL
    unfold originalPureRightStart at hR
    unfold originalJetLower originalJetUpper
    exact ⟨by linarith [D.etaPos],by linarith [D.etaPos]⟩
  obtain ⟨hs,hInv,_⟩ := nativeWhitneyLensSeamCoordinatesTarget_holds.1 side
  have hMap : Tendsto (seamEdgeChart side) (𝓝 (seamEdgeChart side (t.val,0)))
      (𝓝 (t.val,0)) := by
    have h := (hs.continuous.continuousAt :
      ContinuousAt (seamEdgeChart side) (seamEdgeChart side (t.val,0))).tendsto
    rwa [hInv (t.val,0)] at h
  filter_upwards [hMap.eventually hStrip] with q hq hI
  have hI' : seamEdgeChart side (seamEdgeChart side q) ∈ interior lens := by rwa [hInv q]
  simpa only [hInv q] using hq hI'

/-- A whole frontier room on the same lens, with all interior corrected-cap
incidences localized to the compact residual source. -/
theorem nativeWhitneyCapRelativeSupportTarget_holds : nativeWhitneyCapRelativeSupportTarget := by
  intro X ι _ _ _ _ S g R E i j D C h₀ h₁ cap d
  let good : Set Plane := {q | q ∈ interior lens → D.β (planeCoordinates.symm q) ∉ cap}
  have hGood : frontier lens ⊆ interior good := by
    intro q hq
    apply mem_interior_iff_mem_nhds.mpr
    obtain ⟨t,ht|ht⟩ := frontier_lens_edges hq
    · rw [ht]
      change ∀ᶠ z : Plane in 𝓝 (diam t.val),
        z ∈ interior lens → D.β (planeCoordinates.symm z) ∉ cap
      exact original_edge_cap_avoidance D h₀ h₁ false t
    · rw [ht]
      change ∀ᶠ z : Plane in 𝓝 (upper t.val),
        z ∈ interior lens → D.β (planeCoordinates.symm z) ∉ cap
      have hZ : seamEdgeChart true (t.val,0) = upper t.val := by simp [seamEdgeChart,upper]
      simpa only [hZ] using original_edge_cap_avoidance D h₀ h₁ true t
  let U : Set ℂ := planeCoordinates ⁻¹' interior good
  have hU : IsOpen U := isOpen_interior.preimage planeCoordinates.continuous
  have hFrontEq : planeCoordinates ⁻¹' frontier lens = frontier complexLens :=
    planeCoordinates.toHomeomorph.preimage_frontier lens
  have hIntEq : planeCoordinates ⁻¹' interior lens = interior complexLens :=
    planeCoordinates.toHomeomorph.preimage_interior lens
  have hFrontier : frontier complexLens ⊆ U := by
    rw [← hFrontEq]
    exact preimage_mono hGood
  have hResidual : complexLens \ U ⊆ interior complexLens := by
    intro z hz
    by_contra h
    exact hz.2 (hFrontier ⟨subset_closure hz.1,h⟩)
  have hAvoid (z : ℂ) (hz : z ∈ U ∩ interior complexLens) : D.β z ∉ cap ∧ d z ∉ cap := by
    have hInterior : planeCoordinates z ∈ interior lens := by
      have hZ : z ∈ planeCoordinates ⁻¹' interior lens := by
        rw [hIntEq]
        exact hz.2
      exact hZ
    have hOld := interior_subset hz.1 hInterior
    rw [planeCoordinates.symm_apply_apply] at hOld
    refine ⟨hOld,?_⟩
    by_cases hDom : z ∈ lowerTwistActualDomain C.δ
    · intro hCap
      exact (C.twist.homotopy_room 1 z hDom).2 (Or.inl hCap)
    · have hSupport : z ∉ lowerTwistActualSupport C.δ := by
        rintro ⟨w,hw,rfl⟩
        apply hDom
        change ActualNativeWhitneyLowerTwistFit.lowerTwistFitInverse C.δ
          (ActualNativeWhitneyLowerTwistFit.lowerTwistFitSource C.δ w) ∈
          ActualNativeWhitneyLowerTwistFit.lowerTwistFitDomain
        rw [C.twist.fit.source_left_inv w]
        exact C.twist.fit.support_in_domain hw
      have hEq : d z = D.β z := C.twist.outside_support_fixed 1 hSupport
      rwa [hEq]
  refine ⟨U,hU,hFrontier,hAvoid,compact_complexLens.diff hU,hResidual,?_⟩
  intro z hz hCap
  exact ⟨interior_subset hz,fun h => (hAvoid z ⟨h,hz⟩).2 hCap⟩

end Poincare4D.ActualNativeWhitneyCapRelativeSupport
#print axioms Poincare4D.ActualNativeWhitneyCapRelativeSupport.nativeWhitneyCapRelativeSupportTarget_holds
