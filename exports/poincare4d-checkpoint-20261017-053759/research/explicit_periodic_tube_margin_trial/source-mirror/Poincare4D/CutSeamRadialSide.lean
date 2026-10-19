import Poincare4D.CutSeamRadialCoordinates
import Poincare4D.CocoreHemisphereChart
import Poincare4D.BoundaryPeriodicOutside

/-! Which side of the original co-core is occupied by the actual radial
extension. The test uses its varying normal radius and the exact original
co-core box in the same S3 hemisphere. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutSeamRadialSide
open Set Metric Topology
open GlobalSelfPlumbing CutSeamRadialCoordinates

theorem longLength_sub_one (z : source) :
    longLength (slope z) ‖1-(z:Plane)‖ - 1 =
      -((1-portRadius)*radialNorm (slope z)/(radialNorm (slope z)-portRadius)) *
        (z:Plane).re := by
  rw [norm_eq_realFactor]
  have algebra (R D x : ℝ) (hd : D-R ≠ 0) :
      R+(1-R)*((1-x)*D-R)/(D-R)-1 = -((1-R)*D/(D-R))*x := by
    field_simp [hd]
    ring
  exact algebra portRadius (radialNorm (slope z)) (z:Plane).re
    (radialNorm_sub_portRadius_pos _).ne'

theorem one_le_longLength_iff (z : source) :
    1 ≤ longLength (slope z) ‖1-(z:Plane)‖ ↔ (z:Plane).re ≤ 0 := by
  have hk : 0 < (1-portRadius)*radialNorm (slope z)/
      (radialNorm (slope z)-portRadius) :=
    div_pos (mul_pos (by norm_num : 0 < 1-portRadius) (radialNorm_pos _))
      (radialNorm_sub_portRadius_pos _)
  have he := longLength_sub_one z
  constructor <;> intro h <;> nlinarith

theorem one_lt_longLength_iff (z : source) :
    1 < longLength (slope z) ‖1-(z:Plane)‖ ↔ (z:Plane).re < 0 := by
  have hk : 0 < (1-portRadius)*radialNorm (slope z)/
      (radialNorm (slope z)-portRadius) :=
    div_pos (mul_pos (by norm_num : 0 < 1-portRadius) (radialNorm_pos _))
      (radialNorm_sub_portRadius_pos _)
  have he := longLength_sub_one z
  constructor <;> intro h <;> nlinarith

/-- Complete co-core membership for the real varying-radius extension;
the normal angle is arbitrary and both original port labels are retained. -/
theorem chart_mem_cocore_iff (negative b : Bool) (z : source) (θ : ℝ)
    (hy : |slope z| ≤ 3) :
    CocoreSphereChart.chart negative b
      (slope z,(normalRadius / longLength (slope z) ‖1-(z:Plane)‖) • (Circle.exp θ : ℂ)) ∈
        range (CutParentCocore.sphereCocore negative b) ↔ (z:Plane).re ≤ 0 := by
  have hL : 0 < longLength (slope z) ‖1-(z:Plane)‖ :=
    (by norm_num : (0:ℝ) < portRadius).trans (longLength_gt _ z.property.2)
  have hr : 0 < normalRadius := by norm_num [normalRadius]
  rw [CocoreSphereChart.chart_mem_cocore_iff]
  change (slope z ∈ Icc (-3:ℝ) 3 ∧
    (normalRadius / longLength (slope z) ‖1-(z:Plane)‖) • (Circle.exp θ : ℂ) ∈
      closedBall 0 normalRadius) ↔ _
  rw [mem_Icc,and_iff_right (abs_le.mp hy),mem_closedBall_zero_iff,norm_smul,
    Real.norm_of_nonneg (div_pos hr hL).le,Circle.norm_coe,mul_one,
    div_le_iff₀ hL]
  have hm : normalRadius ≤ normalRadius * longLength (slope z) ‖1-(z:Plane)‖ ↔
      1 ≤ longLength (slope z) ‖1-(z:Plane)‖ := by
    constructor <;> intro h <;> nlinarith
  exact hm.trans (one_le_longLength_iff z)

theorem gamma_re_nonpos_iff {s : ℝ} (hs : s ∈ Icc 0 1) (u : ℝ) :
    (BoundaryPeriodicOutside.gamma s u).re ≤ 0 ↔ (1/2:ℝ) ≤ s := by
  have hh := BoundaryPeriodicOutside.hump_nonneg hs
  have hb : 0 ≤ portRadius + 5*portRadius*BoundaryPeriodicOutside.hump s := by positivity
  have hsin := mul_nonneg hb (sub_nonneg.mpr (Real.sin_le_one (u/2)))
  have hf : 0 < 1 + 2*BoundaryPeriodicOutside.hump s -
      (portRadius + 5*portRadius*BoundaryPeriodicOutside.hump s)*Real.sin (u/2) := by
    norm_num [portRadius] at *
    nlinarith
  rw [BoundaryPeriodicOutside.gamma_re]
  unfold BoundaryPeriodicOutside.gammaX
  constructor <;> intro h <;> nlinarith

/-- Near either cut end, the continued chart lies in the original co-core
exactly on the continuation side s≥1/2 (equivalently cut time tau≤0). -/
theorem gamma_chart_mem_cocore_iff (negative b : Bool) {s : ℝ}
    (hs : s ∈ Icc 0 1) (u θ : ℝ)
    (hz : BoundaryPeriodicOutside.gamma s u ∈ source)
    (hy : |slope (BoundaryPeriodicOutside.gamma s u)| ≤ 3) :
    CocoreSphereChart.chart negative b
      (slope (BoundaryPeriodicOutside.gamma s u),
        (normalRadius / longLength (slope (BoundaryPeriodicOutside.gamma s u))
          ‖1-BoundaryPeriodicOutside.gamma s u‖) • (Circle.exp θ : ℂ)) ∈
        range (CutParentCocore.sphereCocore negative b) ↔ (1/2:ℝ) ≤ s :=
  (chart_mem_cocore_iff negative b ⟨_,hz⟩ θ hy).trans (gamma_re_nonpos_iff hs u)

end Poincare4D.CutSeamRadialSide
