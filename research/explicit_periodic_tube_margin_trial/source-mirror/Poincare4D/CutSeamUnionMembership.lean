import Poincare4D.CutSeamUnionDomain

/-! Complete actual joining-union membership in the localized seam chart.
The original whole tube and both whole feet are accounted for, not only
the fixed transverse line through the selected endpoint. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutSeamUnionChart
open Set Metric Topology unitInterval
open GlobalSelfPlumbing BoundaryPeriodicOutside

theorem chartMap_mem_foot_iff (negative b : Bool) (w₀ : Disk negative)
    (p : Q negative b w₀) (hp : (p:Spatial) ∈ goodDomain negative b w₀) :
    CutSeamSpatialChart.chartMap negative b (w₀:Plane).re (w₀:Plane).im p ∈
      range (CutParentCocore.sphereCocore negative b) ↔ (1/2:ℝ) ≤ (p:Spatial).1.1 := by
  rw [CutSeamSpatialChart.chartMap_formula]
  exact CutSeamRadialSide.gamma_chart_mem_cocore_iff negative b
    ⟨hp.2.1.1.le,hp.2.1.2.le⟩ (p:Spatial).1.2
    (Real.pi/2+CutSeamSpatialChart.phaseShift negative b (p:Spatial).1+(p:Spatial).2)
    (goodDomain_radial hp) (goodDomain_slope_lt hp).le

/-- Every retained original tube parameter has the proved chart formula;
the full original tube time is recovered after the endpoint involution. -/
theorem tubeDomain_chart_eq (negative b : Bool) (w₀ : Disk negative)
    (q : CutDumbbell.Cylinder negative) (hq : q ∈ tubeDomain negative b w₀) :
    CutSeamSpatialChart.chartMap negative b (w₀:Plane).re (w₀:Plane).im
      ⟨tubeCoordinates negative b q,hq.1⟩ = CutTubeBoundary.sphereTube negative q := by
  have ht : (CutTubeSeamRead.endParameter b q.1 : ℝ) < 1/4 := by
    have hs := hq.2.1.1
    change 0 < 1/2-2*(CutTubeSeamRead.endParameter b q.1:ℝ) at hs
    linarith
  have hy : |CutTubeSeamRead.seamY (CutTubeSeamRead.endParameter b q.1) (q.2:Plane).re /
      CutTubeSeamRead.seamA (CutTubeSeamRead.endParameter b q.1) (q.2:Plane).re| ≤ 3 :=
    (goodDomain_slope_lt hq).le
  have he := CutSeamTubeComparison.chartMap_eq_sphereTube negative b
    (w₀:Plane).re (w₀:Plane).im (CutTubeSeamRead.endParameter b q.1) ht q.2 hq.1 hy
  simpa only [tubeCoordinates,endParameter_involutive,Prod.eta] using he

/-- Forward tube membership recovers the original full transverse pair by
injectivity of the actual open chart, not by a fixed-parameter argument. -/
theorem normal_bound_of_tube_image (negative b : Bool) (w₀ : Disk negative)
    (p : Q negative b w₀)
    (hp : CutSeamSpatialChart.chartMap negative b (w₀:Plane).re (w₀:Plane).im p ∈
      CutTubeBoundary.sphereTube negative '' tubeDomain negative b w₀) :
    ‖normalParameter p‖ ≤ ExplicitPeriodicTube.radius negative := by
  obtain ⟨q,hq,he⟩ := hp
  have hi := (CutSeamSpatialChart.isOpenEmbedding_chartMap negative b
    (w₀:Plane).re (w₀:Plane).im).injective ((tubeDomain_chart_eq negative b w₀ q hq).trans he)
  have hv : tubeCoordinates negative b q = (p:Spatial) := congrArg Subtype.val hi
  rw [← hv,normalParameter_tubeCoordinates]
  exact mem_closedBall_zero_iff.mp q.2.property

/-- The tube-side converse constructs the actual original interval and
closed-disk parameters from all three source coordinates. -/
theorem chartMap_mem_tube_of_normal_bound (negative b : Bool) (w₀ : Disk negative)
    (p : Q negative b w₀) (hp : (p:Spatial) ∈ goodDomain negative b w₀)
    (hs : (p:Spatial).1.1 < 1/2)
    (hn : ‖normalParameter p‖ ≤ ExplicitPeriodicTube.radius negative) :
    CutSeamSpatialChart.chartMap negative b (w₀:Plane).re (w₀:Plane).im p ∈
      range (CutTubeBoundary.sphereTube negative) := by
  let τ : I := ⟨(1/2-(p:Spatial).1.1)/2,by constructor <;> linarith [hp.2.1.1]⟩
  let w : Disk negative := ⟨normalParameter p,mem_closedBall_zero_iff.mpr hn⟩
  have he : CutSeamTubeComparison.endCoordinates τ (w:Plane).re (w:Plane).im = (p:Spatial) :=
    endCoordinates_reconstruct p
  have hsource : CutSeamTubeComparison.endCoordinates τ (w:Plane).re (w:Plane).im ∈
      CutSeamSpatialChart.source negative b (w₀:Plane).re (w₀:Plane).im := he.symm ▸ p.property
  have ht : (τ:ℝ) < 1/4 := by dsimp [τ]; linarith [hp.2.1.1]
  have hy : |CutTubeSeamRead.seamY τ (w:Plane).re / CutTubeSeamRead.seamA τ (w:Plane).re| ≤ 3 := by
    change |CutSeamRadialCoordinates.slope
      (gamma (CutSeamTubeComparison.endCoordinates τ (w:Plane).re (w:Plane).im).1.1
        (CutSeamTubeComparison.endCoordinates τ (w:Plane).re (w:Plane).im).1.2)| ≤ 3
    rw [he]
    exact (goodDomain_slope_lt hp).le
  have hc := CutSeamTubeComparison.chartMap_eq_sphereTube negative b
    (w₀:Plane).re (w₀:Plane).im τ ht w hsource hy
  have hpoint : (⟨CutSeamTubeComparison.endCoordinates τ (w:Plane).re (w:Plane).im,hsource⟩ :
      Q negative b w₀) = p := Subtype.ext he
  rw [hpoint] at hc
  exact ⟨(CutTubeSeamRead.endParameter b τ,w),hc.symm⟩

/-- Whole actual three-ball image, in the genuine localized open chart.
Every unwanted tube parameter and the other complete foot were removed
by the actual ambient neighborhood, rather than ignored. -/
theorem chartMap_mem_sphereBall_iff (negative b : Bool) (w₀ : Disk negative)
    (p : Q negative b w₀) (hp : p ∈ localizedSource negative b w₀) :
    CutSeamSpatialChart.chartMap negative b (w₀:Plane).re (w₀:Plane).im p ∈
      range (CutDumbbell.sphereBall negative) ↔
        (1/2:ℝ) ≤ (p:Spatial).1.1 ∨ ‖normalParameter p‖ ≤ ExplicitPeriodicTube.radius negative := by
  constructor
  · intro h
    rcases (CutSeamLocalization.mem_range_sphereBall_iff_of_mem_neighborhood negative b
      (tubeDomain negative b w₀) hp.2).mp h with hf | ht
    · exact Or.inl ((chartMap_mem_foot_iff negative b w₀ p hp.1).mp hf)
    · exact Or.inr (normal_bound_of_tube_image negative b w₀ p ht)
  · intro h
    apply (CutSeamLocalization.mem_range_sphereBall_iff negative _).mpr
    rcases h with hs | hn
    · exact Or.inr ⟨b,(chartMap_mem_foot_iff negative b w₀ p hp.1).mpr hs⟩
    · by_cases hs : (1/2:ℝ) ≤ (p:Spatial).1.1
      · exact Or.inr ⟨b,(chartMap_mem_foot_iff negative b w₀ p hp.1).mpr hs⟩
      · exact Or.inl (chartMap_mem_tube_of_normal_bound negative b w₀ p hp.1 (lt_of_not_ge hs) hn)

theorem localMap_mem_sphereBall_iff (negative b : Bool) (w₀ : Disk negative)
    (p : localizedSource negative b w₀) :
    localMap negative b w₀ p ∈ range (CutDumbbell.sphereBall negative) ↔
      (1/2:ℝ) ≤ (p.val:Spatial).1.1 ∨
        ‖normalParameter p.val‖ ≤ ExplicitPeriodicTube.radius negative :=
  chartMap_mem_sphereBall_iff negative b w₀ p.val p.property

end Poincare4D.CutSeamUnionChart
