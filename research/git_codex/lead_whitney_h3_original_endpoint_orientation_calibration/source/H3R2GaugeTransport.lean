import H3EndpointCornerGauge

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour ICoord)
open Poincare4D.H3.OriginalCorner
  (Four IFour LevelChart LocalAdmission OpenLevelRoom realDet)
open Poincare4D.Thm51Rows34.R2 (IntersectionAmbient OrientedCharts)
open Poincare4D.ActualNativeChartGlobalSignBridge
  (actualChartOrientationGauge actualChartOrientationGauge_unit actual_gauge_locallyConstant)
open Poincare4D.ActualNativeWhitneyUpperGaugeBlock (actual_complex_chart_gauge_product)

namespace Poincare4D.H3.OriginalNativeLens

/-- A native admitted chart reading the actual oriented chart of a fixed
ambient map on its genuine open source. -/
structure R2OrientationPullback {X Y HC E V : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace HC] [ChartedSpace HC X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (I : ModelWithCorners ℝ E HC)
    (O : OrientedCharts V Y) (f : X → Y) (q : X) where
  chart : PartialDiffeomorph I 𝓘(ℝ,V) X V ∞
  center : q ∈ chart.source
  mapped : MapsTo f chart.source (O.chart (f q)).source
  read : EqOn chart (O.chart (f q) ∘ f) chart.source

section PositiveOverlap
variable {X Y HC E V : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace HC]
    [ChartedSpace HC X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {I : ModelWithCorners ℝ E HC} {O : OrientedCharts V Y} {f : X → Y} {p q : X}

theorem original_r2_pullback_positive_transition
    (C : R2OrientationPullback I O f p) (D : R2OrientationPullback I O f q)
    (x : X) (hc : x ∈ C.chart.source) (hd : x ∈ D.chart.source) :
    0 < realDet (fderiv ℝ (C.chart.symm.trans D.chart) (C.chart x)) := by
  let c := C.chart
  let d := D.chart
  let a := O.chart (f p)
  let b := O.chart (f q)
  have hC : c x = a (f x) := C.read hc
  have hD : MapsTo f d.source b.source := D.mapped
  have hAt : ContinuousAt c.symm (c x) :=
    c.symm.contMDiffOn.continuousOn.continuousAt (c.open_target.mem_nhds (c.map_source hc))
  have hx : c.symm (c x) ∈ d.source :=
    (c.left_inv hc).symm ▸ hd
  have hRead : (c.symm.trans d : V → V) =ᶠ[𝓝 (c x)] b ∘ a.symm := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hc),
      hAt.eventually_mem (d.open_source.mem_nhds hx)] with z hz hzD
    have hzC := c.map_target hz
    have hF := C.mapped hzC
    have hZ : a (f (c.symm z)) = z := (C.read hzC).symm.trans (c.right_inv hz)
    have hInv : a.symm z = f (c.symm z) :=
      (congrArg (fun w : V => a.symm w) hZ.symm).trans (a.left_inv hF)
    change d (c.symm z) = b (a.symm z)
    exact (D.read hzD).trans (congrArg b hInv).symm
  change 0 < realDet (fderiv ℝ (c.symm.trans d) (c x))
  rw [hRead.fderiv_eq,hC]
  exact O.positive_transition (f p) (f q) (f x) (C.mapped hc) (hD hd)

end PositiveOverlap

section Ambient
variable {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem original_level_transition_gauge_product
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (c d : LevelChart (S := X)) {x : X} (hc : x ∈ c.source) (hd : x ∈ d.source) :
    endpointRealSign (realDet (fderiv ℝ (c.symm.trans d) (c x))) =
      actualChartOrientationGauge oX c x * actualChartOrientationGauge oX d x := by
  let D := (mfderiv JFour ICoord d x).comp (mfderiv ICoord JFour c.symm (c x))
  have hDer : fderiv ℝ (c.symm.trans d) (c x) = D := by
    apply ContinuousLinearMap.ext
    intro v
    have h := mfderiv_comp_apply_of_eq (c x) (d.mdifferentiableAt (by simp) hd)
      (c.symm.mdifferentiableAt (by simp) (c.map_source hc)) (c.left_inv hc) v
    rw [mfderiv_eq_fderiv] at h
    exact h
  rw [hDer]
  exact actual_complex_chart_gauge_product oX c d x hc hd

theorem original_level_gauge_eq_of_positive_transition
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (c d : LevelChart (S := X)) {x : X} (hc : x ∈ c.source) (hd : x ∈ d.source)
    (h : 0 < realDet (fderiv ℝ (c.symm.trans d) (c x))) :
    actualChartOrientationGauge oX c x = actualChartOrientationGauge oX d x := by
  have hP := original_level_transition_gauge_product oX c d hc hd
  have hS : endpointRealSign (realDet (fderiv ℝ (c.symm.trans d) (c x))) = 1 := by
    unfold endpointRealSign
    rw [sign_pos h]
    rfl
  rw [hS] at hP
  rcases actualChartOrientationGauge_unit oX c x hc with he | he
  · rw [he,one_mul] at hP
    exact he.trans hP
  · rw [he,neg_one_mul] at hP
    omega

def levelR2Pullback {M : IntersectionAmbient X} {q : X}
    (V : OpenLevelRoom M q) (A : LocalAdmission JFour V.pullback q) :
    R2OrientationPullback JFour M.charts M.into q where
  chart := A.restriction
  center := A.restriction_source.symm ▸ A.mem
  mapped := by
    intro x hx
    exact V.in_chart (V.pullback_source ▸ A.sub (A.restriction_source ▸ hx))
  read := fun _ _ => rfl

theorem original_r2_pullback_gauges_agree
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4) {M : IntersectionAmbient X}
    {p q x : X}
    (C : R2OrientationPullback JFour M.charts M.into p)
    (D : R2OrientationPullback JFour M.charts M.into q)
    (hc : x ∈ C.chart.source) (hd : x ∈ D.chart.source) :
    actualChartOrientationGauge oX C.chart x = actualChartOrientationGauge oX D.chart x :=
  original_level_gauge_eq_of_positive_transition oX C.chart D.chart hc hd
    (original_r2_pullback_positive_transition C D x hc hd)

/-- The two named R2 pullback charts at the endpoints of a continuous
preconnected path have the same actual gauge if the path admits native
pullbacks of the given R2 charts point by point. -/
theorem original_r2_pullback_gauge_transport
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4) {M : IntersectionAmbient X}
    {I : Type*} [TopologicalSpace I] [PreconnectedSpace I]
    (γ : I → X) (hγ : Continuous γ)
    (A : ∀ t, R2OrientationPullback JFour M.charts M.into (γ t))
    (s t : I)
    (Cs : R2OrientationPullback JFour M.charts M.into (γ s))
    (Ct : R2OrientationPullback JFour M.charts M.into (γ t)) :
    actualChartOrientationGauge oX Cs.chart (γ s) = actualChartOrientationGauge oX Ct.chart (γ t) := by
  let g := fun u => actualChartOrientationGauge oX (A u).chart (γ u)
  have hLoc : IsLocallyConstant g := IsLocallyConstant.iff_eventually_eq g |>.mpr (by
    intro u
    let c := (A u).chart
    have h₀ : γ u ∈ c.source := (A u).center
    have h₁ : ∀ᶠ y in 𝓝 (γ u), ∃ h : y ∈ c.source,
        actualChartOrientationGauge oX c y = actualChartOrientationGauge oX c (γ u) := by
      have ht := (actual_gauge_locallyConstant oX c).eventually_eq ⟨γ u,h₀⟩
      rw [nhds_subtype_eq_comap,Filter.eventually_comap] at ht
      filter_upwards [ht,c.open_source.mem_nhds h₀] with y hy h
      exact ⟨h,hy ⟨y,h⟩ rfl⟩
    filter_upwards [(hγ.continuousAt (x := u)).eventually h₁] with v hv
    obtain ⟨hv,hSign⟩ := hv
    exact (original_r2_pullback_gauges_agree oX (A v) (A u) (A v).center hv).trans hSign)
  exact (original_r2_pullback_gauges_agree oX Cs (A s) Cs.center (A s).center).trans
    ((hLoc.apply_eq_of_preconnectedSpace s t).trans
      (original_r2_pullback_gauges_agree oX (A t) Ct (A t).center Ct.center))

end Ambient
end Poincare4D.H3.OriginalNativeLens
