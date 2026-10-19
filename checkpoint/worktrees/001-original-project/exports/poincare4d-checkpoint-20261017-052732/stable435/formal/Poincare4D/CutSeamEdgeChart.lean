import Poincare4D.CornerFlatteningCoordinates
import Poincare4D.CutSeamUnionMembership

/-! Actual ambient S3 half-space charts at the complete transverse-disk
edge of either cut-tube endpoint. The whole-union membership theorem and
the actual corner coordinate maps are consumed, rather than assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutSeamEdgeChart
open Set Metric Topology
open GlobalSelfPlumbing ActualParentKirbyBridge
open CutSeamCornerFlat

abbrev Localized (negative b : Bool) (w₀ : CutSeamUnionChart.Disk negative) :=
  CutSeamUnionChart.localizedSource negative b w₀

def localizedCenter (negative b : Bool) (w₀ : CutSeamUnionChart.Disk negative) :
    Localized negative b w₀ :=
  ⟨⟨((1/2,(w₀:Plane).re),(w₀:Plane).im),
    CutSeamSpatialChart.center_mem_source negative b (w₀:Plane).re (w₀:Plane).im⟩,
    CutSeamUnionChart.center_mem_localizedSource negative b w₀⟩

def localizedCoordinates (negative b : Bool) (w₀ : CutSeamUnionChart.Disk negative) :
    Localized negative b w₀ → Spatial := fun p => p.val.val

theorem isOpenEmbedding_localizedCoordinates (negative b : Bool)
    (w₀ : CutSeamUnionChart.Disk negative) :
    IsOpenEmbedding (localizedCoordinates negative b w₀) :=
  (CutSeamSpatialChart.isOpen_source negative b (w₀:Plane).re (w₀:Plane).im).isOpenEmbedding_subtypeVal.comp
    (CutSeamUnionChart.isOpen_localizedSource negative b w₀).isOpenEmbedding_subtypeVal

def originalComparison (negative b : Bool) (w₀ : CutSeamUnionChart.Disk negative) :
    OpenPartialHomeomorph CocoreSphereChart.S3 Spatial := by
  letI : Nonempty (Localized negative b w₀) := ⟨localizedCenter negative b w₀⟩
  exact OpenCoordinateComparison.comparison
    (CutSeamUnionChart.localMap negative b w₀) (localizedCoordinates negative b w₀)
    (CutSeamUnionChart.isOpenEmbedding_localMap negative b w₀)
    (isOpenEmbedding_localizedCoordinates negative b w₀)

theorem originalComparison_source (negative b : Bool) (w₀ : CutSeamUnionChart.Disk negative) :
    (originalComparison negative b w₀).source =
      range (CutSeamUnionChart.localMap negative b w₀) := by
  let : Nonempty (Localized negative b w₀) := ⟨localizedCenter negative b w₀⟩
  exact OpenCoordinateComparison.comparison_source _ _ _ _

theorem originalComparison_apply (negative b : Bool) (w₀ : CutSeamUnionChart.Disk negative)
    (p : Localized negative b w₀) :
    originalComparison negative b w₀ (CutSeamUnionChart.localMap negative b w₀ p) = p.val.val := by
  let : Nonempty (Localized negative b w₀) := ⟨localizedCenter negative b w₀⟩
  exact OpenCoordinateComparison.comparison_apply _ _ _ _ p

theorem localMap_center (negative b : Bool) (w₀ : CutSeamUnionChart.Disk negative) :
    CutSeamUnionChart.localMap negative b w₀ (localizedCenter negative b w₀) =
      CutParentCocore.sphereCocore negative b (tubeCutDisk negative w₀) :=
  CutSeamSpatialChart.chartMap_center_tubeCutDisk negative b w₀

def edgeChart (negative b : Bool) (w₀ : CutSeamUnionChart.Disk negative) (c : ℝ) :
    OpenPartialHomeomorph CocoreSphereChart.S3 Spatial :=
  (originalComparison negative b w₀).trans
    (cornerComparison (ExplicitPeriodicTube.radius negative)
      (ExplicitPeriodicTube.radius_pos negative) c)

theorem endpoint_mem_edgeChart_source (negative b : Bool)
    (w₀ : CutSeamUnionChart.Disk negative) (c : ℝ)
    (hc : parameterMap (ExplicitPeriodicTube.radius negative) c
      (center _ (ExplicitPeriodicTube.radius_pos negative)) =
        ((1/2,(w₀:Plane).re),(w₀:Plane).im)) :
    CutParentCocore.sphereCocore negative b (tubeCutDisk negative w₀) ∈
      (edgeChart negative b w₀ c).source := by
  rw [edgeChart,OpenPartialHomeomorph.trans_source]
  constructor
  · rw [originalComparison_source]
    exact ⟨localizedCenter negative b w₀,localMap_center negative b w₀⟩
  · change originalComparison negative b w₀
      (CutParentCocore.sphereCocore negative b (tubeCutDisk negative w₀)) ∈
        (cornerComparison (ExplicitPeriodicTube.radius negative)
          (ExplicitPeriodicTube.radius_pos negative) c).source
    rw [←localMap_center negative b w₀,originalComparison_apply]
    change ((1/2,(w₀:Plane).re),(w₀:Plane).im) ∈ _
    rw [←hc]
    exact parameterMap_mem_cornerComparison_source _ _ _ _

theorem edgeChart_endpoint (negative b : Bool) (w₀ : CutSeamUnionChart.Disk negative) (c : ℝ)
    (hc : parameterMap (ExplicitPeriodicTube.radius negative) c
      (center _ (ExplicitPeriodicTube.radius_pos negative)) =
        ((1/2,(w₀:Plane).re),(w₀:Plane).im)) :
    edgeChart negative b w₀ c
      (CutParentCocore.sphereCocore negative b (tubeCutDisk negative w₀)) = ((0,0),0) := by
  rw [←localMap_center negative b w₀]
  change cornerComparison (ExplicitPeriodicTube.radius negative)
    (ExplicitPeriodicTube.radius_pos negative) c (originalComparison negative b w₀
    (CutSeamUnionChart.localMap negative b w₀ (localizedCenter negative b w₀))) = _
  rw [originalComparison_apply]
  change cornerComparison (ExplicitPeriodicTube.radius negative)
    (ExplicitPeriodicTube.radius_pos negative) c ((1/2,(w₀:Plane).re),(w₀:Plane).im) = _
  rw [←hc,cornerComparison_center]

theorem mem_sphereBall_iff_edgeChart_nonneg (negative b : Bool)
    (w₀ : CutSeamUnionChart.Disk negative) (c : ℝ) {x : CocoreSphereChart.S3}
    (hx : x ∈ (edgeChart negative b w₀ c).source) :
    x ∈ range (CutDumbbell.sphereBall negative) ↔
      0 ≤ (edgeChart negative b w₀ c x).1.2 := by
  have hs := hx
  rw [edgeChart,OpenPartialHomeomorph.trans_source] at hs
  have hr := hs.1
  rw [originalComparison_source] at hr
  obtain ⟨p,rfl⟩ := hr
  have hp : p.val.val ∈ (cornerComparison (ExplicitPeriodicTube.radius negative)
      (ExplicitPeriodicTube.radius_pos negative) c).source := by
    have hs' := hs.2
    change originalComparison negative b w₀
      (CutSeamUnionChart.localMap negative b w₀ p) ∈
        (cornerComparison (ExplicitPeriodicTube.radius negative)
          (ExplicitPeriodicTube.radius_pos negative) c).source at hs'
    rwa [originalComparison_apply] at hs'
  rw [CutSeamUnionChart.localMap_mem_sphereBall_iff]
  change ((1/2:ℝ) ≤ p.val.val.1.1 ∨
      ‖CutSeamUnionChart.normalParameter p.val.val‖ ≤ ExplicitPeriodicTube.radius negative) ↔
    0 ≤ (cornerComparison (ExplicitPeriodicTube.radius negative)
      (ExplicitPeriodicTube.radius_pos negative) c (originalComparison negative b w₀
      (CutSeamUnionChart.localMap negative b w₀ p))).1.2
  rw [originalComparison_apply]
  exact (cornerComparison_nonneg_iff _ _ c hp).symm

/-- Every original closed-disk edge parameter has an actual ambient S3
chart centered at its endpoint and carrying the entire actual dumbbell
to the standard closed half-space throughout that chart's source. -/
theorem exists_edge_halfSpace_chart (negative b : Bool)
    (w : sphere (0:Plane) (ExplicitPeriodicTube.radius negative)) :
    ∃ e : OpenPartialHomeomorph CocoreSphereChart.S3 Spatial,
      CutParentCocore.sphereCocore negative b
        (tubeCutDisk negative ⟨w.val,sphere_subset_closedBall w.property⟩) ∈ e.source ∧
      e (CutParentCocore.sphereCocore negative b
        (tubeCutDisk negative ⟨w.val,sphere_subset_closedBall w.property⟩)) = ((0,0),0) ∧
      ∀ x ∈ e.source, x ∈ range (CutDumbbell.sphereBall negative) ↔ 0 ≤ (e x).1.2 := by
  let w₀ : CutSeamUnionChart.Disk negative := ⟨w.val,sphere_subset_closedBall w.property⟩
  obtain ⟨c,hc⟩ := exists_parameterMap_center (ExplicitPeriodicTube.radius negative)
    (ExplicitPeriodicTube.radius_pos negative) w
  exact ⟨edgeChart negative b w₀ c,endpoint_mem_edgeChart_source negative b w₀ c hc,
    edgeChart_endpoint negative b w₀ c hc,
    fun _ hx => mem_sphereBall_iff_edgeChart_nonneg negative b w₀ c hx⟩

end Poincare4D.CutSeamEdgeChart
