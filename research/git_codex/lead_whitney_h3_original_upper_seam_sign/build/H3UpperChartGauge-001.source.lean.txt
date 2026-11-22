import H3OriginalUpperSeamSign
import NativeWhitneyUpperGaugeBlockGeometry
import H3ActualCornerOrientation

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour ICoord)
open Poincare4D.WholeWhitneyCollar (Plane)
open Poincare4D.ActualNativeWhitneyOriginalCornerColumn (originalNativeCornerColumn)
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates (seamTime seamEdgeChart)
open Poincare4D.ActualNativeWhitneyPureCornerDiskGerm (originalPureCornerOverlap)
open Poincare4D.ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.H3.OriginalCorner
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.ActualOpenEdgeWhitney (VFour)
open Poincare4D.ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open Poincare4D.ActualNativeWhitneyUpperGaugeBlock
  (actual_complex_chart_gauge_product upperGaugeTubeIdentity upperGaugeTubeIdentity_derivative)
open Poincare4D.ActualNativeChartGlobalSignBridge
  (actualChartOrientationGauge actualChartOrientationGauge_unit actual_gauge_locallyConstant)
open Poincare4D.H3.OriginalCorner (IFour Four)

namespace Poincare4D.H3.OriginalNativeLens

section Charts
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Original nonlinear corner chart with ascending coordinate written first. -/
def originalUpperCornerGaugeChart
    (old : PartialDiffeomorph IFour JFour Four X ∞) :
    PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞ :=
  old.symm.trans (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toDiffeomorph.toPartialDiffeomorph

def originalUpperTubeGaugeChart (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞) :
    PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞ :=
  Φ.symm.trans upperGaugeTubeIdentity.toPartialDiffeomorph

omit [IsManifold JFour ∞ X] in
@[simp] theorem originalUpperCornerGaugeChart_source
    (old : PartialDiffeomorph IFour JFour Four X ∞) :
    (originalUpperCornerGaugeChart old).source = old.target := by
  change old.target ∩ old.symm ⁻¹' univ = old.target
  rw [preimage_univ,inter_univ]

omit [IsManifold JFour ∞ X] in
@[simp] theorem originalUpperTubeGaugeChart_source
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞) :
    (originalUpperTubeGaugeChart Φ).source = Φ.target := by
  change Φ.target ∩ Φ.symm ⁻¹' univ = Φ.target
  rw [preimage_univ,inter_univ]

theorem original_upper_transition_chart_gauges [T2Space X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (old : PartialDiffeomorph IFour JFour Four X ∞)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞) {s : ℝ}
    (hOld : (0,(s : ℂ)) ∈ old.source) (hNew : old (0,(s : ℂ)) ∈ Φ.target) :
    let x := old (0,(s : ℂ))
    let W := originalUpperTransition old Φ x s
    ((SignType.sign (LinearMap.det W.toLinearMap) : SignType) : ℤ) =
      actualChartOrientationGauge oX (originalUpperCornerGaugeChart old) x *
        actualChartOrientationGauge oX (originalUpperTubeGaugeChart Φ) x := by
  let σ := ContinuousLinearEquiv.prodComm ℝ ℂ ℂ
  let c := originalUpperCornerGaugeChart old
  let d := originalUpperTubeGaugeChart Φ
  let z : Four := (0,(s : ℂ))
  let x := old z
  let W := originalUpperTransition old Φ x s
  have hc : x ∈ c.source := (originalUpperCornerGaugeChart_source old).symm ▸ old.map_source hOld
  have hd : x ∈ d.source := (originalUpperTubeGaugeChart_source Φ).symm ▸ hNew
  have hRead : σ.symm (c x) = z := by
    change σ.symm (σ (old.symm (old z))) = z
    rw [σ.symm_apply_apply]
    exact old.left_inv (show z ∈ old.source from hOld)
  have hS : HasMFDerivAt ICoord IFour (σ.symm : (ℂ × ℂ) → Four) (c x)
      σ.symm.toContinuousLinearMap :=
    σ.symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  have hC (v : Four) : mfderiv ICoord JFour c.symm (c x) v =
      mfderiv IFour JFour old z (upperSeamSwap v) := by
    have h := mfderiv_comp_apply_of_eq (c x) (old.mdifferentiableAt (by simp) hOld)
      hS.mdifferentiableAt hRead v
    change mfderiv ICoord JFour c.symm (c x) v = _ at h
    rw [hS.mfderiv] at h
    exact h
  have hD (w : VFour) : mfderiv JFour ICoord d x w = mfderiv JFour TubeModel Φ.symm x w := by
    have h := mfderiv_comp_apply x
      ((upperGaugeTubeIdentity.contMDiff.contMDiffAt (x := Φ.symm x)).mdifferentiableAt (by simp))
      (Φ.symm.mdifferentiableAt (by simp) hNew) w
    change mfderiv JFour ICoord d x w =
      mfderiv TubeModel ICoord upperGaugeTubeIdentity (Φ.symm x) (mfderiv JFour TubeModel Φ.symm x w) at h
    rw [upperGaugeTubeIdentity_derivative] at h
    exact h
  have hEq : (mfderiv JFour ICoord d x).comp (mfderiv ICoord JFour c.symm (c x)) = W := by
    apply ContinuousLinearMap.ext
    intro v
    change mfderiv JFour ICoord d x (mfderiv ICoord JFour c.symm (c x) v) =
      mfderiv JFour TubeModel Φ.symm x (mfderiv IFour JFour old z (upperSeamSwap v))
    let read : VFour →L[ℝ] Four := mfderiv JFour ICoord d x
    exact (congrArg read (hC v)).trans (hD _)
  have h := actual_complex_chart_gauge_product oX c d x hc hd
  change ((SignType.sign (LinearMap.det ((mfderiv JFour ICoord d x).comp
      (mfderiv ICoord JFour c.symm (c x))).toLinearMap) : SignType) : ℤ) = _ at h
  rw [hEq] at h
  exact h

/-- Chart gauge transport along an actual curve through the chart source. -/
theorem original_chart_gauge_along_preconnected
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (γ : ℝ → X) {I : Set ℝ} (hI : IsPreconnected I) (hγ : ContinuousOn γ I)
    (hSrc : MapsTo γ I c.source) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    actualChartOrientationGauge oX c (γ s) = actualChartOrientationGauge oX c (γ t) := by
  let lift : I → c.source := fun t => ⟨γ t,hSrc t.property⟩
  have hLift : Continuous lift := (continuousOn_iff_continuous_domRestrict.mp hγ).subtype_mk _
  let : PreconnectedSpace I := Subtype.preconnectedSpace hI
  exact ((actual_gauge_locallyConstant oX c).comp_continuous hLift).apply_eq_of_preconnectedSpace
    ⟨s,hs⟩ ⟨t,ht⟩

theorem original_upper_corner_gauge_at_center
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (old : PartialDiffeomorph IFour JFour Four X ∞) {r s : ℝ} (hr : 0 < r)
    (hSrc : ∀ u ∈ ball (0 : ℝ) r, (0,(u : ℂ)) ∈ old.source)
    (hs : s ∈ ball (0 : ℝ) r) :
    actualChartOrientationGauge oX (originalUpperCornerGaugeChart old) (old (0,(s : ℂ))) =
      actualChartOrientationGauge oX (originalUpperCornerGaugeChart old) (old 0) := by
  let u : ℝ → Four := fun z => (0,(z : ℂ))
  have hU : Continuous u := continuous_const.prodMk Complex.continuous_ofReal
  have hMaps : MapsTo u (ball (0 : ℝ) r) old.source := fun z hz => hSrc z hz
  have hc : ContinuousOn (old ∘ u) (ball (0 : ℝ) r) :=
    old.contMDiffOn.continuousOn.comp hU.continuousOn hMaps
  have hMem : MapsTo (old ∘ u) (ball (0 : ℝ) r) (originalUpperCornerGaugeChart old).source := by
    intro z hz
    rw [originalUpperCornerGaugeChart_source]
    exact old.map_source (hSrc z hz)
  have h := original_chart_gauge_along_preconnected oX (originalUpperCornerGaugeChart old) (old ∘ u)
    Metric.isPreconnected_ball hc hMem hs (mem_ball_self hr)
  have hZ : u 0 = (0 : Four) := by apply Prod.ext <;> simp [u]
  exact h.trans (congrArg (fun z => actualChartOrientationGauge oX (originalUpperCornerGaugeChart old) (old z)) hZ)

end Charts

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
    {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
    {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
    {C : BPairCertificate B first second χd χa ud vd ua va}

def originalUpperSeamCoefficient
    {rev : Bool} {G : ActualGerms C rev} (N : ActualCorner C rev G)
    {η : ℝ} (V : OriginalRooms C (η/4)) (Tubes : OriginalTubes V)
    (NC : ActualNativeCorner N V.ra) (H : Plane → T.N i 7) (ν : ℝ → ℂ) (t : ℝ) : ℝ :=
  letI := (T.Nsmooth i 7).charts
  letI := (T.Nsmooth i 7).manifold
  let z := seamEdgeChart true (t,0)
  let c := originalNativeCornerColumn NC.data (0,seamTime rev t)
  (((mfderiv JFour TubeModel Tubes.ascending.chart.symm (H z)) c).2 / ν t).im

theorem original_upper_seam_gauge_at_corner
    {rev : Bool} {G : ActualGerms C rev} (N : ActualCorner C rev G)
    {η : ℝ} (V : OriginalRooms C (η/4)) (Tubes : OriginalTubes V)
    (NC : ActualNativeCorner N V.ra) (H : Plane → T.N i 7) (ν : ℝ → ℂ)
    (oX : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
      DifferentialGeometry.ManifoldOrientation JFour (T.N i 7) 4)
    (hη : 0 < η) (hηs : η ≤ 1/64)
    (hWide : letI := (T.Nsmooth i 7).charts; 8*η ≤ NC.data.radius)
    (hRead : OriginalUpperSeamRead N V Tubes NC H ν) :
    letI := (T.Nsmooth i 7).charts
    letI := (T.Nsmooth i 7).manifold
    ∀ t ∈ originalPureCornerOverlap rev η,
      ((SignType.sign (originalUpperSeamCoefficient N V Tubes NC H ν t) : SignType) : ℤ) =
        actualChartOrientationGauge oX (originalUpperCornerGaugeChart N.model.chart) (N.model.chart 0) *
        actualChartOrientationGauge oX (originalUpperTubeGaugeChart Tubes.ascending.chart)
          (H (seamEdgeChart true (t,0))) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  intro t ht
  let z := seamEdgeChart true (t,0)
  let s := seamTime rev t
  let W := originalUpperTransition N.model.chart Tubes.ascending.chart (H z) s
  let a := originalUpperSeamCoefficient N V Tubes NC H ν t
  obtain ⟨_,hPt,hDom,hTgt,_,_,_,_,_,_,_,_,hANe,hPos,hNeg⟩ := hRead t ht
  change a ≠ 0 at hANe
  change 0 < a ↔ 0 < LinearMap.det W.toLinearMap at hPos
  change a < 0 ↔ LinearMap.det W.toLinearMap < 0 at hNeg
  have hSign : SignType.sign a = SignType.sign (LinearMap.det W.toLinearMap) := by
    rcases hANe.lt_or_gt with ha | ha
    · rw [sign_neg ha,sign_neg (hNeg.mp ha)]
    · rw [sign_pos ha,sign_pos (hPos.mp ha)]
  change H z = N.model.chart (0,(s : ℂ)) at hPt
  have h := original_upper_transition_chart_gauges oX N.model.chart Tubes.ascending.chart
    hDom (hPt ▸ hTgt)
  dsimp only at h
  rw [←hPt] at h
  obtain ⟨_,_,hsPos,hsSmall,_,_⟩ := lower_pure_overlap_parameters rev hη hηs ht
  have hMem : s ∈ ball (0 : ℝ) N.model.radius := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hsPos]
    linarith [NC.radius_le]
  have hCenter := original_upper_corner_gauge_at_center oX N.model.chart N.model.radius_pos
    (fun u hu => N.model.square_mem 0 (mem_ball_self N.model.radius_pos) _
      (by simpa only [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hu))
    hMem
  rw [←hPt] at hCenter
  change ((SignType.sign a : SignType) : ℤ) = _
  rw [hSign,h,hCenter]

theorem original_upper_tube_common_gauge
    {η : ℝ} (V : OriginalRooms C (η/4)) (Tubes : OriginalTubes V)
    (oX : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
      DifferentialGeometry.ManifoldOrientation JFour (T.N i 7) 4)
    {s t : ℝ}
    (hs : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold; s ∈ Ioo Tubes.lower Tubes.upper)
    (ht : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold; t ∈ Ioo Tubes.lower Tubes.upper) :
    letI := (T.Nsmooth i 7).charts
    letI := (T.Nsmooth i 7).manifold
    let d := originalUpperTubeGaugeChart Tubes.ascending.chart
    actualChartOrientationGauge oX d (sheetRead (B.a j) χa (ascCurve C s)) =
      actualChartOrientationGauge oX d (sheetRead (B.a j) χa (ascCurve C t)) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  let Φ := Tubes.ascending.chart
  let d := originalUpperTubeGaugeChart Φ
  let u : ℝ → ℂ × ℂ := fun z => (ascCurve C z,0)
  let γ := Φ ∘ u
  have hU : Continuous u := (ascCurve_smooth C).continuous.prodMk continuous_const
  have hSrc : MapsTo u (Ioo Tubes.lower Tubes.upper) Φ.source := by
    intro z hz
    rw [Tubes.ascending.source_eq]
    exact ⟨(Tubes.supported hz).2.2,mem_ball_self Tubes.ascending.radius_pos⟩
  have hγ : ContinuousOn γ (Ioo Tubes.lower Tubes.upper) :=
    Φ.contMDiffOn.continuousOn.comp hU.continuousOn hSrc
  have hMaps : MapsTo γ (Ioo Tubes.lower Tubes.upper) d.source := by
    intro z hz
    rw [originalUpperTubeGaugeChart_source]
    exact Φ.map_source (hSrc hz)
  have hValue (z : ℝ) (hz : z ∈ Ioo Tubes.lower Tubes.upper) :
      γ z = sheetRead (B.a j) χa (ascCurve C z) :=
    (Tubes.ascending.axis _ (Tubes.supported hz).2.2).1
  exact (congrArg (actualChartOrientationGauge oX d) (hValue s hs)).symm.trans
    ((original_chart_gauge_along_preconnected oX d γ isPreconnected_Ioo hγ hMaps hs ht).trans
      (congrArg (actualChartOrientationGauge oX d) (hValue t ht)))

/-- With the endpoint orientation comparison stated on the original chart
centers, the two upper signs are opposite for the same collar and tube. -/
theorem original_upper_pair_opposite_signs_of_endpoint_gauges
    {G₀ : ActualGerms C false} {G₁ : ActualGerms C true}
    {N₀ : ActualCorner C false G₀} {N₁ : ActualCorner C true G₁}
    (Q : CornerPair N₀ N₁) (Tubes : OriginalTubes Q.rooms) (H S : Plane → T.N i 7)
    (ν : ℝ → ℂ)
    (oX : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
      DifferentialGeometry.ManifoldOrientation JFour (T.N i 7) 4)
    (κ : ℤ)
    (h₀ : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
      actualChartOrientationGauge oX (originalUpperCornerGaugeChart N₀.model.chart)
          (N₀.model.chart 0) = κ * B.signs.sign k j first)
    (h₁ : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
      actualChartOrientationGauge oX (originalUpperCornerGaugeChart N₁.model.chart)
          (N₁.model.chart 0) = κ * B.signs.sign k j second)
    (hEdge : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
      PhysicalEdgeQuotientRead (B.a j) χa (ascCurve C) ν Tubes.ascending.chart H S true Q.η)
    (hLeft : OriginalUpperSeamRead N₀ Q.rooms Tubes Q.left H ν)
    (hRight : OriginalUpperSeamRead N₁ Q.rooms Tubes Q.right H ν) :
    ∀ t₀ ∈ originalPureCornerOverlap false Q.η, ∀ t₁ ∈ originalPureCornerOverlap true Q.η,
      ((SignType.sign (originalUpperSeamCoefficient N₀ Q.rooms Tubes Q.left H ν t₀) : SignType) : ℤ) =
        -((SignType.sign (originalUpperSeamCoefficient N₁ Q.rooms Tubes Q.right H ν t₁) : SignType) : ℤ) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  intro t₀ ht₀ t₁ ht₁
  have hSlope₀ := original_upper_seam_gauge_at_corner N₀ Q.rooms Tubes Q.left H ν oX
    Q.η_pos Q.η_small Q.left_wide hLeft t₀ ht₀
  have hSlope₁ := original_upper_seam_gauge_at_corner N₁ Q.rooms Tubes Q.right H ν oX
    Q.η_pos Q.η_small Q.right_wide hRight t₁ ht₁
  have hMid₀ := (lower_pure_overlap_parameters false Q.η_pos Q.η_small ht₀).1
  have hMid₁ := (lower_pure_overlap_parameters true Q.η_pos Q.η_small ht₁).1
  have hTimes {t : ℝ} (ht : t ∈ Ioo (originalJetLower Q.η) (originalJetUpper Q.η)) :
      t ∈ Ioo Tubes.lower Tubes.upper := by
    have hLo := ht.1
    have hHi := ht.2
    unfold originalJetLower at hLo
    unfold originalJetUpper at hHi
    exact ⟨by linarith [Tubes.lower_lt,Q.η_pos],by linarith [Tubes.upper_gt,Q.η_pos]⟩
  have hSame := original_upper_tube_common_gauge Q.rooms Tubes oX (hTimes hMid₀) (hTimes hMid₁)
  dsimp only at hSame
  rw [(hEdge t₀ hMid₀).2.1] at hSlope₀
  rw [(hEdge t₁ hMid₁).2.1] at hSlope₁
  rw [hSlope₀,hSlope₁,h₀,h₁,hSame,original_pair_opposite_labels C]
  ring

end Poincare4D.H3.OriginalNativeLens
