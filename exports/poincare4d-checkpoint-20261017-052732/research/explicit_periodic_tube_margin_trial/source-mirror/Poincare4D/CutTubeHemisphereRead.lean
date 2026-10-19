import Poincare4D.CutTubeQuarterRead
import Poincare4D.HemispherePhysicalRead

/-! The original signed sphere tube in the original co-core hemisphere
chart, with its complete closed complex-disk parameter and true end times. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutTubeSeamRead
open Set Metric Topology ContinuousMap unitInterval
open GlobalSelfPlumbing ActualParentKirbyBridge ParentHalfOutsideCollar CutPlaneRoof
open BoundaryPeriodicFamily CutGeneratorLift

/-- Positive distance to the imaginary cut from either original side. -/
def seamA (τ u : ℝ) : ℝ := 1-(BoundaryPeriodicOutside.gamma (1/2-2*τ) u).re

def seamY (τ u : ℝ) : ℝ := (BoundaryPeriodicOutside.gamma (1/2-2*τ) u).im

def seamAngle (negative b : Bool) (τ u v : ℝ) : ℝ :=
  Real.pi/2 + (if b then 1 else -1 : ℝ) * BoundaryPeriodicLocal.epsilon negative *
    (1-2*BoundaryPeriodicOutside.smoothstep (1/2-2*τ))*u/2+v

/-- The closed formula for the actual absorbed long radius. -/
def seamLength (a Y : ℝ) : ℝ :=
  1-(1-portRadius)*rho a Y*(1-a)/(rho a Y-portRadius*a)

theorem endOutside_vector (negative b : Bool) (τ : I) (hτ : (τ:ℝ) < 1/4)
    (q : Transverse) :
    ((endOutside negative b τ hτ q).val.1 : Plane)-GlobalSelfPlumbing.center b =
      rayVector b (seamA τ q.1) (seamY τ q.1) := by
  cases b
  · change BoundaryPeriodicOutside.gamma (1/2-2*(τ:ℝ)) q.1-1 = _
    apply Complex.ext <;> simp [rayVector,seamA,seamY]
  · change BoundaryPeriodicOutside.gamma (1/2+2*(τ:ℝ)) q.1-(-1) = _
    rw [show (1/2:ℝ)+2*(τ:ℝ)=1-(1/2-2*(τ:ℝ)) by ring,
      BoundaryPeriodicOutside.gamma_reflect]
    apply Complex.ext <;> simp [rayVector,seamA,seamY]; ring

theorem outsideParameter_normalAngle (negative b : Bool) (τ : I)
    (hτ : (τ:ℝ) < 1/4) (u v : ℝ) :
    normalAngle negative (outsideParameter b τ hτ) u v = seamAngle negative b τ u v := by
  cases b <;> dsimp [normalAngle,outsideParameter,seamAngle,BoundaryPeriodicOutside.smoothstep] <;>
    ring

theorem endOutside_normal (negative b : Bool) (τ : I) (hτ : (τ:ℝ) < 1/4)
    (q : Transverse) :
    ((endOutside negative b τ hτ q).val.2 : Plane) =
      normalRadius • (Circle.exp (seamAngle negative b τ q.1 q.2) : Plane) := by
  change normalRadius • (Circle.exp (normalAngle negative (outsideParameter b τ hτ) q.1 q.2) : Plane) = _
  rw [outsideParameter_normalAngle]

theorem seamLength_eq_longLength (negative b : Bool) (τ : I) (hτ : (τ:ℝ) < 1/4)
    (q : Transverse) (ha : 0 < seamA τ q.1) (hy : |seamY τ q.1 / seamA τ q.1| ≤ 3) :
    seamLength (seamA τ q.1) (seamY τ q.1) =
      longLength b (endOutside negative b τ hτ q) :=
  (absorbed_longLength b (endOutside negative b τ hτ q) ha hy
    (endOutside_vector negative b τ hτ q)).symm

theorem seamLength_pos (negative b : Bool) (τ : I) (hτ : (τ:ℝ) < 1/4)
    (q : Transverse) (ha : 0 < seamA τ q.1) (hy : |seamY τ q.1 / seamA τ q.1| ≤ 3) :
    0 < seamLength (seamA τ q.1) (seamY τ q.1) := by
  rw [seamLength_eq_longLength negative b τ hτ q ha hy]
  exact longLength_pos b _

/-- Complete physical coordinates of the original actual near-end tube.
This is derived from the path, the unchanged half-collar, and the proved
roof, not imposed as a coordinate-germ assumption. -/
theorem cutTube_end_physical (negative b : Bool) (τ : I) (hτ : (τ:ℝ) < 1/4)
    (w : CutGeneratorLift.NormalDisk negative)
    (ha : 0 < seamA τ (w:Plane).re)
    (hy : |seamY τ (w:Plane).re / seamA τ (w:Plane).re| ≤ 3) :
    (CutParentCross.cutCrossHomeomorph negative (cutTube negative (endParameter b τ,w)) :
      KinkyPlumbing.Ambient) =
      if b then KinkyPlumbing.signedSwap negative
        ((seamLength (seamA τ (w:Plane).re) (seamY τ (w:Plane).re) /
          rho (seamA τ (w:Plane).re) (seamY τ (w:Plane).re)) •
          rayVector b (seamA τ (w:Plane).re) (seamY τ (w:Plane).re),
          normalRadius • (Circle.exp (seamAngle negative b τ (w:Plane).re (w:Plane).im) : Plane))
      else ((seamLength (seamA τ (w:Plane).re) (seamY τ (w:Plane).re) /
          rho (seamA τ (w:Plane).re) (seamY τ (w:Plane).re)) •
          rayVector b (seamA τ (w:Plane).re) (seamY τ (w:Plane).re),
          normalRadius • (Circle.exp (seamAngle negative b τ (w:Plane).re (w:Plane).im) : Plane)) := by
  let q := ExplicitPeriodicTube.transverseCoordinates (ExplicitPeriodicTube.radius_lt_width negative) w
  rw [cutTube_end_read negative b τ hτ w]
  rw [cutCross_half_coordinates negative b _ ha (endOutside_vector negative b τ hτ q),
    ←seamLength_eq_longLength negative b τ hτ q ha hy, endOutside_normal]
  rfl

/-- Literal hemisphere reading of the complete original complex parameter.
The normal radius is `r/L`, including at the closed parameter-disk edge. -/
theorem sphereTube_end_chart (negative b : Bool) (τ : I) (hτ : (τ:ℝ) < 1/4)
    (w : CutGeneratorLift.NormalDisk negative)
    (ha : 0 < seamA τ (w:Plane).re)
    (hy : |seamY τ (w:Plane).re / seamA τ (w:Plane).re| ≤ 3) :
    CocoreSphereChart.chart negative b
      (seamY τ (w:Plane).re / seamA τ (w:Plane).re,
        (normalRadius / seamLength (seamA τ (w:Plane).re) (seamY τ (w:Plane).re)) •
          (Circle.exp (seamAngle negative b τ (w:Plane).re (w:Plane).im) : Plane)) =
      CutTubeBoundary.sphereTube negative (endParameter b τ,w) := by
  let q := ExplicitPeriodicTube.transverseCoordinates (ExplicitPeriodicTube.radius_lt_width negative) w
  let a := seamA τ (w:Plane).re
  let Y := seamY τ (w:Plane).re
  let L := seamLength a Y
  let N : Plane := normalRadius • (Circle.exp (seamAngle negative b τ (w:Plane).re (w:Plane).im) : Plane)
  let v : KinkyPlumbing.Ambient := if b then KinkyPlumbing.signedSwap negative
      ((L/rho a Y) • rayVector b a Y,N) else ((L/rho a Y) • rayVector b a Y,N)
  have hL : 0 < L := seamLength_pos negative b τ hτ q ha hy
  have hphysical : (CutParentCross.cutCrossHomeomorph negative
      (cutTube negative (endParameter b τ,w)) : KinkyPlumbing.Ambient) = v :=
    cutTube_end_physical negative b τ hτ w ha hy
  let p := CutTubeBoundary.sphereTube negative (endParameter b τ,w)
  have hp : (p : ClosedCrossBall.E4) =
      ‖ClosedCrossBall.coordinates v‖⁻¹ • ClosedCrossBall.coordinates v := by
    exact (CutTubeBoundary.ballTube_boundary_formula negative (endParameter b τ,w)).trans
      (congrArg (fun z : KinkyPlumbing.Ambient =>
        ‖ClosedCrossBall.coordinates z‖⁻¹ • ClosedCrossBall.coordinates z) hphysical)
  have hv : ClosedCrossBall.coordinates v ≠ 0 := by
    intro hz
    have hn := mem_sphere_zero_iff_norm.mp p.property
    rw [hp,hz,smul_zero,norm_zero] at hn
    norm_num at hn
  have hk : 0 < ‖ClosedCrossBall.coordinates v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hscaled : (p : ClosedCrossBall.E4) = ClosedCrossBall.coordinates
      (if b then KinkyPlumbing.signedSwap negative
        (‖ClosedCrossBall.coordinates v‖⁻¹ • ((L/rho a Y) • rayVector b a Y,N))
       else ‖ClosedCrossBall.coordinates v‖⁻¹ • ((L/rho a Y) • rayVector b a Y,N)) := by
    rw [hp, ←ClosedCrossBall.coordinates_smul]
    have hs (b : Bool) (k : ℝ) (v : KinkyPlumbing.Ambient) :
        k • (if b then KinkyPlumbing.signedSwap negative v else v) =
          (if b then KinkyPlumbing.signedSwap negative (k • v) else k • v) := by
      cases b
      · rfl
      · exact (map_smul (KinkyPlumbing.signedSwap negative) k v).symm
    exact congrArg ClosedCrossBall.coordinates
      (hs b ‖ClosedCrossBall.coordinates v‖⁻¹ ((L/rho a Y) • rayVector b a Y,N))
  have he := chart_eq_of_scaled_physical negative b p ha hL hk N hscaled
  convert he using 1
  congr 1
  apply Prod.ext
  · rfl
  · change (normalRadius/L) • (Circle.exp _ : Plane) = (1/L) • (normalRadius • (Circle.exp _ : Plane))
    rw [smul_smul]
    congr 1
    ring

/-- The original whole-parameter tube actually lies in this same selected
co-core hemisphere on the explicit coordinate domain. -/
theorem sphereTube_end_mem_hemisphere (negative b : Bool) (τ : I)
    (hτ : (τ:ℝ) < 1/4) (w : CutGeneratorLift.NormalDisk negative)
    (ha : 0 < seamA τ (w:Plane).re)
    (hy : |seamY τ (w:Plane).re / seamA τ (w:Plane).re| ≤ 3) :
    CutTubeBoundary.sphereTube negative (endParameter b τ,w) ∈
      CocoreSphereChart.targetHemisphere negative b := by
  rw [←sphereTube_end_chart negative b τ hτ w ha hy]
  exact (CocoreSphereChart.chartHomeomorph negative b _).property

/-- Explicit inverse-chart value, with its actual range membership proved
above rather than postulated as a coordinate-germ hypothesis. -/
theorem sphereTube_end_inverse (negative b : Bool) (τ : I)
    (hτ : (τ:ℝ) < 1/4) (w : CutGeneratorLift.NormalDisk negative)
    (ha : 0 < seamA τ (w:Plane).re)
    (hy : |seamY τ (w:Plane).re / seamA τ (w:Plane).re| ≤ 3) :
    (CocoreSphereChart.chartHomeomorph negative b).symm
      ⟨CutTubeBoundary.sphereTube negative (endParameter b τ,w),
        sphereTube_end_mem_hemisphere negative b τ hτ w ha hy⟩ =
      (seamY τ (w:Plane).re / seamA τ (w:Plane).re,
        (normalRadius / seamLength (seamA τ (w:Plane).re) (seamY τ (w:Plane).re)) •
          (Circle.exp (seamAngle negative b τ (w:Plane).re (w:Plane).im) : Plane)) := by
  apply (CocoreSphereChart.chartHomeomorph negative b).injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (sphereTube_end_chart negative b τ hτ w ha hy).symm

end Poincare4D.CutTubeSeamRead
