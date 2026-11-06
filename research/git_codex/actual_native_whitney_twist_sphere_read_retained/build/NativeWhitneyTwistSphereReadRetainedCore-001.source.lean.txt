import NativeWhitneyTwistSphereReadRetainedTarget
import NativeWhitneySignedBoundaryProtectedRoomCore
import NativeWhitneyTwistPatchTransitionCore
import NativeWhitneyTwistCommonSignCore
import NativeWhitneyTwistWholeBottomCore
import NativeWhitneyTwistPatchIndexCore
import NativeWhitneyTwistRectangleBaselineCore
import NativeWhitneyTwistWindingAtRoomCore
import NativeWhitneyTwistZeroExtensionCore
import NativeWhitneyTwistNewHitTransverseCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistSphereReadRetained
open ActualNativeWhitneyMiddleEdgeRooms (sphereDoubleImages)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyTwistNewHitTransverse (nativeWhitneyTwistNewHitTransverseTarget_holds)
open ActualNativeWhitneySignedBoundaryProtectedRoom (nativeWhitneySignedBoundaryProtectedRoomTarget_holds)
open ActualNativeWhitneyLowerTwistChart (lowerTwistBaseline)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistOriginalSource lowerTwistClosedBox)
open ActualNativeWhitneyTwistCommonSign
  (nativeWhitneyTwistCommonSignTarget_holds lowerTwistSignAnchor)
open ActualNativeWhitneyTwistPatchTransition (nativeWhitneyTwistPatchTransitionTarget_holds)
open ActualNativeWhitneyTwistWholeBottom (nativeWhitneyTwistWholeBottomTarget_holds)
open ActualNativeWhitneyTwistPatchIndex
  (nativeWhitneyTwistPatchIndexTarget_holds lowerTwistPatchFrontierBase)
open ActualNativeWhitneyTwistRectangleBaseline (nativeWhitneyTwistRectangleBaselineTarget_holds)
open ActualNativeWhitneyTwistWindingAtRoom (nativeWhitneyTwistWindingAtRoomTarget_holds)
open ActualNativeWhitneyTwistZeroExtension (nativeWhitneyTwistZeroExtensionTarget_holds)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualIntegerFramingObstruction (integerWinding)
open RectangleRadialExcision (rectangle)

/-- Keep the already-proved original sphere read while packaging the one
selected correction. All winding and extension inputs are the actual suppliers. -/
theorem nativeWhitneyTwistSphereReadRetainedTarget_holds :
    nativeWhitneyTwistSphereReadRetainedTarget := by
  intro X ι _ _ _ _ S g R E i j D
  let forbidden := g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S
  obtain ⟨ε,Ψ,hε,hChartSource,hChartTarget,_hCenter,_hChartFormula,hSphereRead,
    hOpenBaseline,hSheetRead,hIso⟩ := D.twistRoom
  obtain ⟨r₀,V,hr₀,hr₀ε,hr₀Small,_hVopen,_hVcenter,_hVTube,hExterior,hAvoid,
    hBox₀,_hCompact₀,hBoxImage₀,hBaseline₀,hOldDisk₀⟩ := hIso
  let r := min r₀ (1/16 : ℝ)
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  have hrLe : r ≤ r₀ := min_le_left _ _
  have hrSmall : r ≤ 1/8 := hrLe.trans hr₀Small
  have hSub : lowerTwistClosedBox r ⊆ lowerTwistClosedBox r₀ := by
    intro q hq
    exact ⟨⟨closedBall_subset_closedBall hrLe hq.1.1,closedBall_subset_closedBall hrLe hq.1.2⟩,
      closedBall_subset_closedBall hrLe hq.2.1,closedBall_subset_closedBall hrLe hq.2.2⟩
  have hBox : lowerTwistClosedBox r ⊆ Ψ.source := hSub.trans hBox₀
  have hBaseline (t : ℝ) (ht : t ∈ closedBall (1/2 : ℝ) r) (s : ℝ)
      (hs : s ∈ closedBall (0 : ℝ) r) :
      (lowerTwistOriginalSource (t,s) ∈ complexLens ↔ 0 ≤ s) ∧
        Ψ (lowerTwistBaseline t s) = D.β (lowerTwistOriginalSource (t,s)) :=
    let h := hBaseline₀ t (closedBall_subset_closedBall hrLe ht) s (closedBall_subset_closedBall hrLe hs)
    ⟨h.1,h.2.1⟩
  obtain ⟨_,_,sign,_hAxis,hSignUnit,_hAxisSign,hCommon⟩ :=
    nativeWhitneyTwistCommonSignTarget_holds nativeWhitneyTwistPatchTransitionTarget_holds
      X D.β D.smooth Ψ D.B r V (range S) forbidden D.χ D.comparison hr hBox hBaseline
  let m := -sign * integerWinding D.loop
  have hm : integerWinding D.loop + sign*m = 0 := by
    dsimp only [m]
    rcases hSignUnit with hs | hs <;> rw [hs] <;> ring
  have hSphere q (hq : q ∈ Ψ.source) :
      Ψ q ∈ range S ↔ q.2.1 = 0 ∧ q.2.2 = 0 := (hSphereRead q hq).2
  have hSheet t ht := (hSheetRead t ht).2
  obtain ⟨_hr,_hrε,_hr16,_hBox,_hCompact,hBoxImage,_hBaseline,_hOldDisk,
    δ,G,_hδ,_hδBound,_hFixed,_hNative,hQuot,hNonzero,hWholeBottom⟩ :=
    nativeWhitneyTwistWholeBottomTarget_holds X ι S g R E i j D Ψ ε r₀ V m
      hr₀ hr₀ε hr₀Small hBox₀ hBoxImage₀ hAvoid hSphere hBaseline₀ hOldDisk₀ hSheet
  obtain ⟨B',z,L,_t,_hClosed,_hGerm,hMatch,hZ,hContinuous,_hInverse,hRead,_ht,_hz,_hAnchor,hSign⟩ :=
    hCommon δ m G
  obtain ⟨b,hb,newRead,hNewRead,hIndex⟩ :=
    nativeWhitneyTwistPatchIndexTarget_holds X D.β Ψ r V (range S) forbidden δ m
      G B' z L hZ hContinuous hRead
  obtain ⟨zOld,oldRead,hZOld,hOldRead,hSides⟩ :=
    nativeWhitneyTwistRectangleBaselineTarget_holds X D.β D.smooth Ψ D.B r δ V (range S)
      forbidden m G hBox hBaseline
  let zNew (q : frontier rectangle) := z (lowerTwistPatchFrontierBase q)
  have hIndexSign : integerWinding (newRead.comp ⟨b,b.continuous⟩) = -sign*m :=
    hIndex.trans (congrArg (fun s : ℤ => -s*m) (hSign lowerTwistSignAnchor))
  obtain ⟨newLoop,hNewLoop,hChange⟩ :=
    nativeWhitneyTwistWindingAtRoomTarget_holds X ι S g R E i j D Ψ r δ V m sign G hrSmall B' hMatch hQuot hNonzero
      (fun u hu => (hWholeBottom u hu).2.2.2.2) b hb oldRead newRead zOld zNew
      hZOld (fun q => hZ (lowerTwistPatchFrontierBase q)) hOldRead hNewRead
      (fun p hp => (hSides B' z hZ hMatch newRead hNewRead p hp).2.2) hIndexSign
  have hZero : integerWinding newLoop = 0 := hChange.trans hm
  obtain ⟨boundarySection,_W,hBoundary,_hW,hExtension,hAll⟩ :=
    nativeWhitneyTwistZeroExtensionTarget_holds X ι S g R E i j D Ψ r δ V m G B' newLoop hQuot hNonzero hNewLoop
  obtain ⟨ext,hExtContinuous,hExtNonzero,_hExtCircle,hExtFrontier⟩ := hAll hZero
  have hOldInverse (t : ℝ) (ht : t ∈ ball (1/2 : ℝ) ε) (s : ℝ) (hs : s ∈ ball (0 : ℝ) ε) :
      Ψ.symm (D.β (lowerTwistOriginalSource (t,s))) = lowerTwistBaseline t s := by
    have h := hOpenBaseline t ht s hs
    exact (congrArg Ψ.symm h.2.2.2.1.symm).trans h.2.2.2.2
  let Z : CorrectedOriginalWhitneyData D := {
    ε := ε
    Ψ := Ψ
    r₀ := r₀
    r := r
    V := V
    δ := δ
    m := m
    sign := sign
    ε_pos := hε
    chart_source := hChartSource
    chart_target := hChartTarget
    r₀_pos := hr₀
    r₀_lt := hr₀ε
    r_eq := rfl
    box_source := hBox
    box_image := hBoxImage
    exterior_avoid := hExterior
    forbidden_avoid := hAvoid
    original_open_inverse := hOldInverse
    twist := G
    coordinates := B'
    relative_coordinates := hMatch
    newLoop := newLoop
    sign_unit := hSignUnit
    winding_change := hChange
    winding_zero := hZero
    boundarySection := boundarySection
    boundary_exact := hBoundary
    has_extension := hExtension.mpr hZero
    extension := ext
    extension_continuous := hExtContinuous
    extension_nonzero := hExtNonzero
    extension_frontier := hExtFrontier }
  exact ⟨Z,hSphere⟩

theorem nativeWhitneyTwistSphereReadRetainedFromPairTarget_holds :
    nativeWhitneyTwistSphereReadRetainedFromPairTarget := by
  intro X ι _ _ _ _ oX S g R E i j μ hR hS hg hSr hSi hgr hgi hSP hDP hPair hμ hi hj
  obtain ⟨D⟩ := nativeWhitneySignedBoundaryProtectedRoomTarget_holds X ι oX S g R E i j μ
    hR hS hg hSr hSi hgr hgi hSP hDP hPair hμ hi hj
  obtain ⟨Z,hSheet⟩ := nativeWhitneyTwistSphereReadRetainedTarget_holds X ι S g R E i j D
  exact ⟨D,Z,hSheet,nativeWhitneyTwistNewHitTransverseTarget_holds X ι S g R E i j D Z hS hSr hSheet⟩

end Poincare4D.ActualNativeWhitneyTwistSphereReadRetained
#print axioms Poincare4D.ActualNativeWhitneyTwistSphereReadRetained.nativeWhitneyTwistSphereReadRetainedTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyTwistSphereReadRetained.nativeWhitneyTwistSphereReadRetainedFromPairTarget_holds
