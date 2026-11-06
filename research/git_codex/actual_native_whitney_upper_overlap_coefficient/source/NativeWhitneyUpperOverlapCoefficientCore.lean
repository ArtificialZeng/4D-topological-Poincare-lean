import NativeWhitneyUpperOverlapCoefficientTarget
import NativeWhitneyUpperGaugeBlockCore
import NativeWhitneyUpperSignTransportCore
import NativeWhitneyUpperCornerTransitionCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyUpperOverlapCoefficient
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel middleTubeOverlap)
open ActualNativeWhitneyOriginalPairCollar
  (OriginalPairCornerData originalPairCornerMap originalPairCornerAlpha)
open ActualNativeWhitneyLensSeamCoordinates (seamTime seamScale)
open ActualNativeWhitneySmoothInwardGerm (nativeStripInwardField)
open ActualNativeWhitneyOriginalCornerColumn (originalNativeCornerColumn)
open ActualNativeWhitneyPureCornerDiskGerm (PureCornerDiskGerm originalPureCornerOverlap)
open ActualNativeWhitneyCornerAxisAnchor (OriginalCornerAxisAnchor)
open ActualNativeWhitneyAnchoredArcAxes (AnchoredOriginalArcAxes)
open ActualNativeWhitneyAnchoredEndpointSign (anchoredCornerComplexChart)
open ActualNativeWhitneyMiddleHorizontalSign (middleHorizontalDerivative)
open ActualNativeChartGlobalSignBridge (actualChartOrientationGauge)
open ActualNativeWhitneyUpperGaugeBlock (realDetSign nativeWhitneyUpperGaugeBlockTarget_holds)
open ActualNativeWhitneyUpperSignTransport
  (nativeWhitneyUpperHorizontalColumnTarget_holds nativeWhitneyUpperCornerGaugeTransportTarget_holds)
open ActualNativeWhitneyUpperCornerTransition (nativeWhitneyUpperCornerTransitionTarget_holds)

theorem nativeWhitneyUpperOverlapCoefficientTarget_holds :
    nativeWhitneyUpperOverlapCoefficientTarget := by
  intro hFrame
  obtain ⟨b,hb,hBlocks⟩ := nativeWhitneyUpperGaugeBlockTarget_holds
  refine ⟨b,hb,?_⟩
  intro X ι _ _ _ _ oX S g R E i j Γ Δ G₀ G₁ β P η δ Φ W U ρ l u ν
    hη hDelta hRank hAnchor₀ hAnchor₁ hAxes₀ hAxes₁ hPure₀ hPure₁ hMiddle h01 hChart hJet
  have hChartPoint := hChart.2.2.2.2.2.2.2.2
  have one (rev : Bool) (k : ι) (G : OriginalPairCornerData S g R Γ Δ rev)
      (hAnchor : OriginalCornerAxisAnchor S g R E k G.chart)
      (hAxes : AnchoredOriginalArcAxes S g R E k G)
      (hPure : PureCornerDiskGerm G β P true η)
      (hJetSide : ∀ t ∈ originalPureCornerOverlap rev η,
        ν t = (seamScale rev t)⁻¹ •
          nativeStripInwardField Φ (originalPairCornerMap S g Γ Δ rev G.chart) true (seamTime rev t)) :
      OriginalUpperOverlapCoefficient oX E k G Φ b ν η := by
    intro t ht s p v N c d
    have hAt := hPure t ht
    have hs : s ∈ ball (0 : ℝ) G.radius := hAt.2.2.2.2.2.1.2
    have hScale : 0 < seamScale rev t := hAt.2.2.2.1
    have hMid := hMiddle hAt.1
    have hInterval := h01 hMid
    have hTime : seamTime rev s = t := by
      change seamTime rev (seamTime rev t) = t
      cases rev <;> simp [seamTime]
    have hy : Δ (seamTime rev s) ∈ ball (0 : ℂ) R := by
      rw [hTime]
      exact hDelta t ⟨hInterval.1.le,hInterval.2.le⟩
    have hOverlap :
        middleTubeOverlap (g '' closedBall (0 : ℂ) R) g W (Δ (seamTime rev s)) Φ := by
      rw [hTime]
      exact (hChartPoint t hMid).2.2.2.2
    obtain ⟨hc,_,_,_,hTB,hRead,hBlockSign⟩ :=
      hBlocks X oX S g R Γ Δ rev G Φ W s hs hy hOverlap
        (hRank _ (ball_subset_closedBall hy))
    obtain ⟨hp,_,_,_,hHorizontal⟩ :=
      nativeWhitneyUpperHorizontalColumnTarget_holds X ι S g R E k Γ Δ rev G β P η
        Φ b W U ρ l u hb hPure hAxes hMiddle h01 hChart t ht
    have hCornerGauge := (nativeWhitneyUpperCornerGaugeTransportTarget_holds
      X ι oX S g R E k Γ Δ rev G hAnchor).2.2 p hc
    obtain ⟨_,_,_,A,hAOne,hAI,hSigns⟩ :=
      nativeWhitneyUpperCornerTransitionTarget_holds X S g R Γ Δ rev G Φ W s hs hy hOverlap
        (hRank _ (ball_subset_closedBall hy))
    obtain ⟨hν,_,hPos,hNeg⟩ := hSigns t (ν t) rfl hScale (hJetSide t ht)
    let a := fderiv ℝ (originalPairCornerAlpha S Γ rev G.chart) 0 (1 : ℝ)
    have ha : a ≠ 0 := (G.axis_rank 0 (mem_ball_self G.radius_pos)).1
    have hFrameSign := (hFrame _ a A hTB ha
      (hAOne.trans (hRead a).symm) (hAI.trans (hRead (MixedCornerFrame.quarterTurn a)).symm)).2.2
    have hDetNe : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
    have hCoefficient :
        SignType.sign (N v / ν t).im = SignType.sign (LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)) := by
      rcases hDetNe.lt_or_gt with hn | hp'
      · rw [sign_neg (hNeg.mpr hn),sign_neg hn]
      · rw [sign_pos (hPos.mpr hp'),sign_pos hp']
    refine ⟨hp,hν,?_⟩
    rw [hCoefficient,hFrameSign]
    change realDetSign _ = _
    rw [hBlockSign,hHorizontal,hCornerGauge]
    rw [show actualChartOrientationGauge oX d p = actualChartOrientationGauge oX d (g (Δ t))
      from congrArg (actualChartOrientationGauge oX d) hp]
  refine ⟨one false i G₀ hAnchor₀ hAxes₀ hPure₀ ?_,one true j G₁ hAnchor₁ hAxes₁ hPure₁ ?_⟩
  · intro t ht
    change 4*η-(η/2)/4 < t ∧ t < 4*η-(η/2)/8 at ht
    apply hJet.left_germ
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · intro t ht
    change 1-4*η+(η/2)/8 < t ∧ t < 1-4*η+(η/2)/4 at ht
    apply hJet.right_germ
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

end Poincare4D.ActualNativeWhitneyUpperOverlapCoefficient
#print axioms Poincare4D.ActualNativeWhitneyUpperOverlapCoefficient.nativeWhitneyUpperOverlapCoefficientTarget_holds
