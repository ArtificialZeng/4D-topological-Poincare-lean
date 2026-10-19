import Poincare4D.CutSeamSpatialChart
import Poincare4D.CutTubeHemisphereRead
import Poincare4D.CocoreLateralCoordinates

/-! The genuine three-dimensional seam chart agrees pointwise with both
ends of the original sphere tube, retaining every closed complex parameter.
Each such parameter has an actual positive time neighborhood on which the
chart domain and the cut-plane roof conditions hold. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutSeamTubeComparison
open Set Metric Topology Filter unitInterval
open GlobalSelfPlumbing BoundaryPeriodicOutside CutTubeSeamRead

def endCoordinates (τ u v : ℝ) : CutSeamSpatialChart.Spatial := ((1/2-2*τ,u),v)

theorem continuous_endCoordinates (u v : ℝ) :
    Continuous (fun τ => endCoordinates τ u v) := by
  unfold endCoordinates
  fun_prop

/-- The global radial chart and the original physical roof calculation
give precisely the same long length, without a prescribed equality. -/
theorem longLength_eq_seamLength (z : CutSeamRadialCoordinates.source) :
    CutSeamRadialCoordinates.longLength (CutSeamRadialCoordinates.slope z) ‖1-(z:Plane)‖ =
      seamLength (1-(z:Plane).re) (z:Plane).im := by
  rw [CutSeamRadialCoordinates.longLength_eq_collar_ratio]
  unfold seamLength
  rw [CutSeamRadialCoordinates.rho_eq_norm]
  have hd : ‖1-(z:Plane)‖-portRadius*(1-(z:Plane).re) ≠ 0 := by
    rw [← CutSeamRadialCoordinates.rho_eq_norm]
    exact (CutPlaneRoof.denominator_pos (sub_pos.mpr z.property.1) (z:Plane).im).ne'
  generalize portRadius = R at hd ⊢
  field_simp [hd]
  ring

/-- Pointwise comparison with the original whole-parameter sphere tube.
The conditions are the actual open-chart membership and the cut-plane
height bound; the equality itself is not an input. -/
theorem chartMap_eq_sphereTube (negative b : Bool) (u₀ v₀ : ℝ)
    (τ : I) (hτ : (τ:ℝ) < 1/4) (w : CutGeneratorLift.NormalDisk negative)
    (hp : endCoordinates τ (w:Plane).re (w:Plane).im ∈
      CutSeamSpatialChart.source negative b u₀ v₀)
    (hy : |seamY τ (w:Plane).re / seamA τ (w:Plane).re| ≤ 3) :
    CutSeamSpatialChart.chartMap negative b u₀ v₀
      ⟨endCoordinates τ (w:Plane).re (w:Plane).im,hp⟩ =
        CutTubeBoundary.sphereTube negative (endParameter b τ,w) := by
  have hr : gamma (1/2-2*(τ:ℝ)) (w:Plane).re ∈ CutSeamRadialCoordinates.source := hp.1.2
  have ha : 0 < seamA τ (w:Plane).re := sub_pos.mpr hr.1
  rw [CutSeamSpatialChart.chartMap_formula]
  change CocoreSphereChart.chart negative b
    (CutSeamRadialCoordinates.slope (gamma (1/2-2*(τ:ℝ)) (w:Plane).re),
      (normalRadius / CutSeamRadialCoordinates.longLength
        (CutSeamRadialCoordinates.slope (gamma (1/2-2*(τ:ℝ)) (w:Plane).re))
        ‖1-gamma (1/2-2*(τ:ℝ)) (w:Plane).re‖) •
        (Circle.exp (seamAngle negative b τ (w:Plane).re (w:Plane).im):Plane)) = _
  rw [longLength_eq_seamLength ⟨gamma (1/2-2*(τ:ℝ)) (w:Plane).re,hr⟩]
  exact sphereTube_end_chart negative b τ hτ w ha hy

@[simp] theorem seamA_zero (u : ℝ) : seamA 0 u = 1 := by
  unfold seamA
  simp only [mul_zero,sub_zero]
  rw [CutFacePlanarChart.gamma_midpoint]
  simp

@[simp] theorem seamY_zero (u : ℝ) : seamY 0 u = CocoreAttachmentChart.height u := by
  unfold seamY
  simp only [mul_zero,sub_zero]
  rw [CutFacePlanarChart.gamma_midpoint]
  simp

theorem continuous_seamA (u : ℝ) : Continuous (fun τ => seamA τ u) := by
  have hγ : Continuous (fun τ : ℝ => gamma (1/2-2*τ) u) :=
    continuous_gamma.comp (show Continuous (fun τ : ℝ => ((1/2-2*τ:ℝ),u)) by fun_prop)
  exact continuous_const.sub (Complex.continuous_re.comp hγ)

theorem continuous_seamY (u : ℝ) : Continuous (fun τ => seamY τ u) := by
  have hγ : Continuous (fun τ : ℝ => gamma (1/2-2*τ) u) :=
    continuous_gamma.comp (show Continuous (fun τ : ℝ => ((1/2-2*τ:ℝ),u)) by fun_prop)
  exact Complex.continuous_im.comp hγ

theorem continuousAt_seamSlope_zero (u : ℝ) :
    ContinuousAt (fun τ => seamY τ u / seamA τ u) 0 :=
  (continuous_seamY u).continuousAt.div (continuous_seamA u).continuousAt (by simp)

/-- Full closed-disk edge parameters have strict actual cut-plane height
margin, from the previously proved original lateral-chart source. -/
theorem height_abs_lt_three (negative : Bool) (w : CutGeneratorLift.NormalDisk negative) :
    |CocoreAttachmentChart.height (w:Plane).re| < 3 :=
  abs_lt.mpr (CocoreLateralChart.closedDisk_mem_source negative w).1

theorem eventually_mem_source (negative b : Bool) (w : CutGeneratorLift.NormalDisk negative) :
    ∀ᶠ τ : ℝ in 𝓝 0, endCoordinates τ (w:Plane).re (w:Plane).im ∈
      CutSeamSpatialChart.source negative b (w:Plane).re (w:Plane).im := by
  apply (continuous_endCoordinates (w:Plane).re (w:Plane).im).continuousAt.eventually
  exact (CutSeamSpatialChart.isOpen_source negative b (w:Plane).re (w:Plane).im).mem_nhds
    (by simpa only [endCoordinates,mul_zero,sub_zero] using
      CutSeamSpatialChart.center_mem_source negative b (w:Plane).re (w:Plane).im)

/-- All geometric domain conditions hold on a produced genuine real
neighborhood of time zero, rather than being assumed for the endpoint. -/
theorem eventually_endpoint_conditions (negative b : Bool)
    (w : CutGeneratorLift.NormalDisk negative) :
    ∀ᶠ τ : ℝ in 𝓝 0,
      endCoordinates τ (w:Plane).re (w:Plane).im ∈
        CutSeamSpatialChart.source negative b (w:Plane).re (w:Plane).im ∧
      τ < 1/4 ∧ 0 < seamA τ (w:Plane).re ∧
      |seamY τ (w:Plane).re / seamA τ (w:Plane).re| < 3 := by
  have ha : ∀ᶠ τ : ℝ in 𝓝 0, 0 < seamA τ (w:Plane).re := by
    apply continuousAt_const.eventually_lt (continuous_seamA (w:Plane).re).continuousAt
    simp
  have hy : ∀ᶠ τ : ℝ in 𝓝 0, |seamY τ (w:Plane).re / seamA τ (w:Plane).re| < 3 := by
    apply (continuousAt_seamSlope_zero (w:Plane).re).abs.eventually_lt continuousAt_const
    simpa using height_abs_lt_three negative w
  have ht : ∀ᶠ τ : ℝ in 𝓝 0, τ < 1/4 := by
    exact continuousAt_id.eventually_lt continuousAt_const (by norm_num)
  filter_upwards [eventually_mem_source negative b w,ht,ha,hy] with τ hs ht ha hy
  exact ⟨hs,ht,ha,hy⟩

/-- A positive interval for each original closed transverse parameter,
with both actual endpoint choices and full chart/tube equality. -/
theorem exists_endpoint_neighborhood (negative b : Bool)
    (w : CutGeneratorLift.NormalDisk negative) :
    ∃ η : ℝ, 0 < η ∧ ∀ τ : I, (τ:ℝ) < η →
      ∃ hp : endCoordinates τ (w:Plane).re (w:Plane).im ∈
          CutSeamSpatialChart.source negative b (w:Plane).re (w:Plane).im,
        0 < seamA τ (w:Plane).re ∧
        |seamY τ (w:Plane).re / seamA τ (w:Plane).re| < 3 ∧
        CutSeamSpatialChart.chartMap negative b (w:Plane).re (w:Plane).im
          ⟨endCoordinates τ (w:Plane).re (w:Plane).im,hp⟩ =
            CutTubeBoundary.sphereTube negative (endParameter b τ,w) := by
  obtain ⟨η,hη,h⟩ := Metric.eventually_nhds_iff.mp (eventually_endpoint_conditions negative b w)
  refine ⟨η,hη,?_⟩
  intro τ hτ
  have hd : dist (τ:ℝ) 0 < η := by simpa only [Real.dist_eq,sub_zero,abs_of_nonneg τ.property.1] using hτ
  obtain ⟨hp,ht,ha,hy⟩ := h hd
  exact ⟨hp,ha,hy,chartMap_eq_sphereTube negative b (w:Plane).re (w:Plane).im τ ht w hp hy.le⟩

end Poincare4D.CutSeamTubeComparison
