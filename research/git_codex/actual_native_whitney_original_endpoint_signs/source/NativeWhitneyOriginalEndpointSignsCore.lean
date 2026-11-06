import NativeWhitneyOriginalEndpointSignsLiteral
import NativeWhitneyLowerOverlapCoefficientCore
import NativeWhitneyUpperOverlapCoefficientCore
import NativeWhitneyCornerFrameDetCore
import NativeWhitneyUpperSignTransportCore
import NativeWhitneyMarkedSphereChartCore
import NativeWhitneyCommonMiddleSignsCore
import NativeWhitneyAnchoredEndpointSignCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyOriginalEndpointSigns
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData)
open ActualNativeWhitneyCornerAxisAnchor (OriginalCornerAxisAnchor)
open ActualNativeWhitneyAnchoredArcAxes (AnchoredOriginalArcAxes)
open ActualNativeWhitneyPureCornerDiskGerm (PureCornerDiskGerm originalPureCornerOverlap)
open ActualNativeWhitneyOriginalPairCollarJets
  (originalJetLower originalJetUpper originalPureLeftEnd originalPureRightStart)
open ActualNativeWhitneyLowerOverlapCoefficient (nativeWhitneyLowerOverlapCoefficientTarget_holds)
open ActualNativeWhitneyUpperOverlapCoefficient (nativeWhitneyUpperOverlapCoefficientTarget_holds)
open ActualNativeWhitneyCornerFrameDet (nativeWhitneyCornerFrameDetTarget_holds)
open ActualNativeWhitneyUpperSignTransport (nativeWhitneyUpperMiddleGaugeTransportTarget_holds)
open ActualNativeWhitneyCommonMiddleSigns (nativeWhitneyCommonMiddleSignsTarget_holds)
open ActualNativeWhitneyMarkedSphereChart
  (markedSphereComplexChart nativeWhitneyMarkedSphereChartSignTarget_holds
    nativeWhitneyMarkedSphereChartArcSignTarget_holds)
open ActualNativeWhitneySphereChartSign (sphereChartOutwardSign)
open ActualNativeWhitneyUpperGaugeBlock (realDetSign)
open ActualNativeWhitneyMiddleHorizontalSign (middleHorizontalDerivative)
open ActualNativeWhitneyAnchoredEndpointSign
  (anchoredCornerComplexChart nativeWhitneyAnchoredEndpointSignTarget_holds)
open ActualNativeSpherePositiveFrame (spherePositiveFrameExistsTarget_holds)
open ActualNativeChartGlobalSignBridge
  (actualChartOrientationGauge actualChartOrientationGauge_unit orientedSpherePlaneCoefficient)

private def intSign (x : ℝ) : ℤ := ((SignType.sign x : SignType) : ℤ)

private theorem intSign_unit {x : ℝ} (hx : x ≠ 0) : intSign x = 1 ∨ intSign x = -1 := by
  rcases lt_or_gt_of_ne hx with h|h
  · exact Or.inr (by simp [intSign,sign_neg h])
  · exact Or.inl (by simp [intSign,sign_pos h])

private theorem int_unit_ne_zero {s : ℤ} (h : s = 1 ∨ s = -1) : s ≠ 0 := by
  rcases h with h|h <;> simp [h]

private theorem real_mul_pos_of_intSign {x : ℝ} {s : ℤ} (hx : x ≠ 0)
    (hs : intSign x = s) : 0 < (s : ℝ) * x := by
  rcases lt_or_gt_of_ne hx with h|h
  · have hs' : s = -1 := hs.symm.trans (by simp [intSign,sign_neg h])
    simpa [hs'] using neg_pos.mpr h
  · have hs' : s = 1 := hs.symm.trans (by simp [intSign,sign_pos h])
    simpa [hs'] using h

private theorem cast_int_unit {s : ℤ} (h : s = 1 ∨ s = -1) :
    (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by
  rcases h with h|h <;> simp [h]

theorem nativeWhitneyOriginalEndpointSignsTarget_holds :
    nativeWhitneyOriginalEndpointSignsTarget := by
  intro X ι _ _ _ _ oX S g R E i j μ Γ Δ G₀ G₁ β P η δ e ΦS ΦD WS WD US UD ρS ρD l u ν
    hμ hI hJ hΓ0 hΓ1 hΓ hΔ hS hg hRankS hRankD hη hBand hDom heS heT
    hA0 hA1 hAxes0 hAxes1 hPure0 hPure1 hChartS hChartD hJet
  let SD : ℝ → ℤ := fun t => realDetSign (middleHorizontalDerivative ΦD g (Δ t))
  let SS : ℝ → ℤ := fun t => realDetSign (middleHorizontalDerivative ΦS (S ∘ e.symm) (e (Γ t)))
  let SE : ℝ → ℤ := fun t => sphereChartOutwardSign e (Γ t)
  let C₀ := actualChartOrientationGauge oX (anchoredCornerComplexChart G₀.chart) (S (E i).val.1)
  let C₁ := actualChartOrientationGauge oX (anchoredCornerComplexChart G₁.chart) (S (E j).val.1)
  let K₀ := sphereChartOutwardSign (markedSphereComplexChart (E i).val.1) (E i).val.1
  let K₁ := sphereChartOutwardSign (markedSphereComplexChart (E j).val.1) (E j).val.1
  have hMarked {k : ι} {rev : Bool} (G : OriginalPairCornerData S g R Γ Δ rev)
      (hA : OriginalCornerAxisAnchor S g R E k G.chart) :
      ∃ v w, ActualCompressionCapSign.positiveFrame (E k).val.1 v w ∧
        orientedSpherePlaneCoefficient oX S g (E k).val.1 (E k).val.2 (E k).property v w =
          actualChartOrientationGauge oX (anchoredCornerComplexChart G.chart) (S (E k).val.1) *
            sphereChartOutwardSign (markedSphereComplexChart (E k).val.1) (E k).val.1 := by
    obtain ⟨_,_,K,hK,hCoef⟩ :=
      nativeWhitneyAnchoredEndpointSignTarget_holds X ι oX S g R E k G.chart hA
    obtain ⟨v,w,hvw⟩ := spherePositiveFrameExistsTarget_holds (E k).val.1
    have hChart := (nativeWhitneyMarkedSphereChartSignTarget_holds (E k).val.1).2 K v w hK hvw
    refine ⟨v,w,hvw,?_⟩
    rw [hCoef v w,hChart]
  obtain ⟨v₀,w₀,hvw₀,hMark₀⟩ := hMarked G₀ hA0
  obtain ⟨v₁,w₁,hvw₁,hMark₁⟩ := hMarked G₁ hA1
  have hCK₀ : C₀*K₀ = -μ := hMark₀.symm.trans (hI v₀ w₀ hvw₀)
  have hCK₁ : C₁*K₁ = μ := hMark₁.symm.trans (hJ v₁ w₁ hvw₁)
  have hμ0 := int_unit_ne_zero hμ
  have hC₀ : C₀ ≠ 0 := by
    intro hz
    apply neg_ne_zero.mpr hμ0
    rw [←hCK₀,hz,zero_mul]
  have hC₁ : C₁ ≠ 0 := by
    intro hz
    apply hμ0
    rw [←hCK₁,hz,zero_mul]
  have hCommon := nativeWhitneyCommonMiddleSignsTarget_holds X S g R Γ Δ e ΦS ΦD WS WD US UD
    ρS ρD l u heS heT hΓ hDom hS hg hRankS hRankD
    (fun t ht => ball_subset_closedBall (hΔ t (Ioo_subset_Icc_self (hDom ht)))) hChartS hChartD
  obtain ⟨b,_,hUpper⟩ :=
    nativeWhitneyUpperOverlapCoefficientTarget_holds nativeWhitneyCornerFrameDetTarget_holds
  obtain ⟨hU₀,hU₁⟩ := hUpper X ι oX S g R E i j Γ Δ G₀ G₁ β P η δ ΦD WD UD ρD l u ν
    hη hΔ hRankD hA0 hA1 hAxes0 hAxes1 hPure0 hPure1 hBand hDom hChartD hJet
  let d := ΦD.symm.trans b.toPartialDiffeomorph
  let uD : ℝ → ℤ := fun t => actualChartOrientationGauge oX d (g (Δ t))
  obtain ⟨_,hGaugeSource,hGaugeEq⟩ := nativeWhitneyUpperMiddleGaugeTransportTarget_holds
    X oX g R Δ ΦD b WD UD ρD l u hg hChartD
  have hRawLower {k : ι} {rev : Bool} (G : OriginalPairCornerData S g R Γ Δ rev)
      (hAxes : AnchoredOriginalArcAxes S g R E k G)
      (hEnd : Γ (seamTime rev 0) = (E k).val.1)
      (hPure : PureCornerDiskGerm G β P true η)
      (t : ℝ) (ht : t ∈ originalPureCornerOverlap rev η) :
      t ∈ Ioo l u ∧ nativeLowerEndpointCoefficient G e ΦS t ≠ 0 ∧
      intSign (nativeLowerEndpointCoefficient G e ΦS t) =
        (if rev then -1 else 1) * SS t * SE t *
          sphereChartOutwardSign (markedSphereComplexChart (E k).val.1) (E k).val.1 := by
    obtain ⟨htJ,_,_,_,_,hCorner,_⟩ := hPure t ht
    have htM := hBand htJ
    have hUnit := Ioo_subset_Icc_self (hDom htM)
    have hs : seamTime rev t ∈ ball (0 : ℝ) G.radius := hCorner.2
    have hArc := nativeWhitneyMarkedSphereChartArcSignTarget_holds
      X ι S g R E k Γ Δ rev G t hAxes hEnd hUnit hs
    obtain ⟨_,ha,hSign⟩ := nativeWhitneyLowerOverlapCoefficientTarget_holds
      X ι S g R E k Γ Δ rev G e ΦS WS US ρS l u t hS hRankS heS hΓ hDom htM hAxes hChartS hs
    have hOut := hArc.2.2 t right_mem_uIcc
    refine ⟨htM,ha,?_⟩
    change intSign (nativeLowerEndpointCoefficient G e ΦS t) =
      (if rev then -1 else 1) * SS t * SE t *
        sphereChartOutwardSign (markedSphereComplexChart (E k).val.1) (Γ t) at hSign
    rw [hOut] at hSign
    exact hSign
  have hEnd0 : Γ (seamTime false 0) = (E i).val.1 := hΓ0
  have hEnd1 : Γ (seamTime true 0) = (E j).val.1 := by simpa [seamTime] using hΓ1
  obtain ⟨t₀,ht₀⟩ : (originalPureCornerOverlap false η).Nonempty := by
    change (Ioo (originalJetLower η) (originalPureLeftEnd η)).Nonempty
    exact nonempty_Ioo.mpr (by unfold originalJetLower originalPureLeftEnd; linarith)
  obtain ⟨t₁,ht₁⟩ : (originalPureCornerOverlap true η).Nonempty := by
    change (Ioo (originalPureRightStart η) (originalJetUpper η)).Nonempty
    exact nonempty_Ioo.mpr (by unfold originalPureRightStart originalJetUpper; linarith)
  have ht₀M := (hRawLower G₀ hAxes0 hEnd0 hPure0 t₀ ht₀).1
  let A₀ := SS t₀ * SE t₀ * K₀
  let A₁ := (-1 : ℤ) * SS t₀ * SE t₀ * K₁
  let B₀ := C₀ * uD t₀ * SD t₀
  let B₁ := C₁ * uD t₀ * SD t₀
  have hL₀ (t : ℝ) (ht : t ∈ originalPureCornerOverlap false η) :
      nativeLowerEndpointCoefficient G₀ e ΦS t ≠ 0 ∧
        intSign (nativeLowerEndpointCoefficient G₀ e ΦS t) = A₀ := by
    obtain ⟨htM,hn,hSg⟩ := hRawLower G₀ hAxes0 hEnd0 hPure0 t ht
    obtain ⟨hSS,_,hSE⟩ := hCommon.2 t htM t₀ ht₀M
    change SS t = SS t₀ at hSS
    change SE t = SE t₀ at hSE
    refine ⟨hn,?_⟩
    change intSign (nativeLowerEndpointCoefficient G₀ e ΦS t) = 1 * SS t * SE t * K₀ at hSg
    rw [one_mul,hSS,hSE] at hSg
    exact hSg
  have hL₁ (t : ℝ) (ht : t ∈ originalPureCornerOverlap true η) :
      nativeLowerEndpointCoefficient G₁ e ΦS t ≠ 0 ∧
        intSign (nativeLowerEndpointCoefficient G₁ e ΦS t) = A₁ := by
    obtain ⟨htM,hn,hSg⟩ := hRawLower G₁ hAxes1 hEnd1 hPure1 t ht
    obtain ⟨hSS,_,hSE⟩ := hCommon.2 t htM t₀ ht₀M
    change SS t = SS t₀ at hSS
    change SE t = SE t₀ at hSE
    refine ⟨hn,?_⟩
    change intSign (nativeLowerEndpointCoefficient G₁ e ΦS t) = (-1 : ℤ) * SS t * SE t * K₁ at hSg
    rw [hSS,hSE] at hSg
    exact hSg
  have hN₀ : B₀ ≠ 0 := mul_ne_zero
    (mul_ne_zero hC₀ (int_unit_ne_zero (actualChartOrientationGauge_unit oX d _ (hGaugeSource t₀ ht₀M))))
    (hCommon.1 t₀ ht₀M).2.1
  have hN₁ : B₁ ≠ 0 := mul_ne_zero
    (mul_ne_zero hC₁ (int_unit_ne_zero (actualChartOrientationGauge_unit oX d _ (hGaugeSource t₀ ht₀M))))
    (hCommon.1 t₀ ht₀M).2.1
  have hR₀ (t : ℝ) (ht : t ∈ originalPureCornerOverlap false η) :
      nativeUpperEndpointCoefficient G₀ ΦD ν t ≠ 0 ∧
        intSign (nativeUpperEndpointCoefficient G₀ ΦD ν t) = B₀ := by
    have htM := (hRawLower G₀ hAxes0 hEnd0 hPure0 t ht).1
    have hSg := (hU₀ t ht).2.2
    change intSign (nativeUpperEndpointCoefficient G₀ ΦD ν t) = C₀ * uD t * SD t at hSg
    have hG : uD t = uD t₀ := hGaugeEq t htM t₀ ht₀M
    have hSD : SD t = SD t₀ := (hCommon.2 t htM t₀ ht₀M).2.1
    rw [hG,hSD] at hSg
    have hSg' : intSign (nativeUpperEndpointCoefficient G₀ ΦD ν t) = B₀ := hSg
    refine ⟨?_,hSg'⟩
    intro hz
    exact hN₀ (hSg'.symm.trans (by simp [hz,intSign]))
  have hR₁ (t : ℝ) (ht : t ∈ originalPureCornerOverlap true η) :
      nativeUpperEndpointCoefficient G₁ ΦD ν t ≠ 0 ∧
        intSign (nativeUpperEndpointCoefficient G₁ ΦD ν t) = B₁ := by
    have htM := (hRawLower G₁ hAxes1 hEnd1 hPure1 t ht).1
    have hSg := (hU₁ t ht).2.2
    change intSign (nativeUpperEndpointCoefficient G₁ ΦD ν t) = C₁ * uD t * SD t at hSg
    have hG : uD t = uD t₀ := hGaugeEq t htM t₀ ht₀M
    have hSD : SD t = SD t₀ := (hCommon.2 t htM t₀ ht₀M).2.1
    rw [hG,hSD] at hSg
    have hSg' : intSign (nativeUpperEndpointCoefficient G₁ ΦD ν t) = B₁ := hSg
    refine ⟨?_,hSg'⟩
    intro hz
    exact hN₁ (hSg'.symm.trans (by simp [hz,intSign]))
  let J := SS t₀ * SE t₀ * uD t₀ * SD t₀
  have hProd : A₀ * B₀ = A₁ * B₁ := by
    calc
      _ = J * (C₀*K₀) := by dsimp only [A₀,B₀,J]; ring
      _ = -J * (C₁*K₁) := by rw [hCK₀,hCK₁]; ring
      _ = _ := by dsimp only [A₁,B₁,J]; ring
  have hA₀u : A₀ = 1 ∨ A₀ = -1 := (hL₀ t₀ ht₀).2 ▸ intSign_unit (hL₀ t₀ ht₀).1
  have hA₁u : A₁ = 1 ∨ A₁ = -1 := (hL₁ t₁ ht₁).2 ▸ intSign_unit (hL₁ t₁ ht₁).1
  have hB₀u : B₀ = 1 ∨ B₀ = -1 := (hR₀ t₀ ht₀).2 ▸ intSign_unit (hR₀ t₀ ht₀).1
  let ε : ℤ := A₀ * B₀
  have hεu : ε = 1 ∨ ε = -1 := by
    rcases hA₀u with h|h <;> rcases hB₀u with h'|h' <;> norm_num [ε,h,h']
  have hε₀ : ε * A₀ = B₀ := by
    rcases hA₀u with h|h <;> simp [ε,h]
  have hε₁ : ε * A₁ = B₁ := by
    have h : ε = A₁ * B₁ := hProd
    rw [h]
    rcases hA₁u with h'|h' <;> simp [h']
  refine ⟨(A₀ : ℝ),(A₁ : ℝ),(ε : ℝ),cast_int_unit hA₀u,cast_int_unit hA₁u,
    cast_int_unit hεu,?_,?_⟩
  · intro t ht
    refine ⟨real_mul_pos_of_intSign (hL₀ t ht).1 (hL₀ t ht).2,?_⟩
    have h := real_mul_pos_of_intSign (hR₀ t ht).1 ((hR₀ t ht).2.trans hε₀.symm)
    simpa only [Int.cast_mul,mul_assoc] using h
  · intro t ht
    refine ⟨real_mul_pos_of_intSign (hL₁ t ht).1 (hL₁ t ht).2,?_⟩
    have h := real_mul_pos_of_intSign (hR₁ t ht).1 ((hR₁ t ht).2.trans hε₁.symm)
    simpa only [Int.cast_mul,mul_assoc] using h

end Poincare4D.ActualNativeWhitneyOriginalEndpointSigns
#print axioms Poincare4D.ActualNativeWhitneyOriginalEndpointSigns.nativeWhitneyOriginalEndpointSignsTarget_holds
