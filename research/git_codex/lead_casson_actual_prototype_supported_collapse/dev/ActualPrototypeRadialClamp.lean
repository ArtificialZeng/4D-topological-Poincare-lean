import ActualUnaryShellRadialGuard
import ActualWhiteheadExteriorCoverDomain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum

open Set Metric Topology
open scoped unitInterval
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualDesignOpenCharts (toPair)
open ActualFrontier (rawRadialClosedDisk)

private theorem radialDen_pos (p : PrototypeAmbient) : 0 < max 2 ‖p.2‖ :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- Keep the angular coordinate and clamp the normal radius to two. -/
def prototypeClamp (p : PrototypeAmbient) : Parameters :=
  (p.1, ⟨(2 / max 2 ‖p.2‖ : ℝ) • p.2, by
    apply mem_closedBall_zero_iff.mpr
    have hd := radialDen_pos p
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) hd.le), div_mul_eq_mul_div,
      div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)⟩)

theorem continuous_prototypeClamp : Continuous prototypeClamp := by
  exact continuous_fst.prodMk
    (((continuous_const.div (continuous_const.max continuous_snd.norm)
      (fun p => (radialDen_pos p).ne')).smul continuous_snd).subtype_mk _)

theorem prototypeClamp_toPair (p : Parameters) : prototypeClamp (toPair p) = p := by
  have hp : ‖(p.2 : ℂ)‖ ≤ 2 := mem_closedBall_zero_iff.mp p.2.property
  apply injective_toPair_parameter
  change (p.1, (2 / max 2 ‖(p.2 : ℂ)‖ : ℝ) • (p.2 : ℂ)) = (p.1, (p.2 : ℂ))
  rw [max_eq_left hp]
  norm_num

/-- The outer annulus uses the affine radius (2ho-2-delta).
The angular coordinate and the normal direction are fixed. -/
def prototypeRake (δ : ℝ) (p : PrototypeAmbient) : PrototypeAmbient :=
  (p.1, ((2 * ‖p.2‖ - 2 - δ) / max 2 ‖p.2‖ : ℝ) • p.2)

theorem continuous_prototypeRake (δ : ℝ) : Continuous (prototypeRake δ) :=
  continuous_fst.prodMk
    (((((continuous_const.mul continuous_snd.norm).sub continuous_const).sub continuous_const).div
      (continuous_const.max continuous_snd.norm) (fun p => (radialDen_pos p).ne')).smul continuous_snd)

theorem prototypeRake_norm {δ : ℝ} (hδ : 0 < δ) {p : PrototypeAmbient}
    (hp : 2 + δ / 2 ≤ ‖p.2‖) :
    ‖(prototypeRake δ p).2‖ = 2 * ‖p.2‖ - 2 - δ := by
  have hpos : 0 < ‖p.2‖ := by linarith
  have hnum : 0 ≤ 2 * ‖p.2‖ - 2 - δ := by linarith
  change ‖((2 * ‖p.2‖ - 2 - δ) / max 2 ‖p.2‖ : ℝ) • p.2‖ = _
  rw [max_eq_right (show 2 ≤ ‖p.2‖ by linarith), norm_smul,
    Real.norm_of_nonneg (div_nonneg hnum hpos.le), div_mul_cancel₀ _ hpos.ne']

theorem prototypeRake_mem_closedDisk {δ : ℝ} (hδ : 0 < δ) {p : PrototypeAmbient}
    (hp : 2 + δ / 2 ≤ ‖p.2‖) (hq : p ∈ rawRadialClosedDisk (2 + δ)) :
    prototypeRake δ p ∈ rawRadialClosedDisk (2 + δ) := by
  change ‖p.2‖ ≤ 2 + δ at hq
  change ‖(prototypeRake δ p).2‖ ≤ 2 + δ
  rw [prototypeRake_norm hδ hp]
  linarith

theorem prototypeRake_eq_clamp {δ : ℝ} {p : PrototypeAmbient}
    (hp : ‖p.2‖ = 2 + δ / 2) : prototypeRake δ p = toPair (prototypeClamp p) := by
  have h : 2 * ‖p.2‖ - 2 - δ = 2 := by linarith
  change (p.1, ((2 * ‖p.2‖ - 2 - δ) / max 2 ‖p.2‖ : ℝ) • p.2) =
    (p.1, (2 / max 2 ‖p.2‖ : ℝ) • p.2)
  rw [h]

theorem prototypeRake_eq_self {δ : ℝ} (hδ : 0 < δ) {p : PrototypeAmbient}
    (hp : ‖p.2‖ = 2 + δ) : prototypeRake δ p = p := by
  have hg : 2 * ‖p.2‖ - 2 - δ = max 2 ‖p.2‖ := by
    rw [max_eq_right (show 2 ≤ ‖p.2‖ by linarith)]
    linarith
  change (p.1, ((2 * ‖p.2‖ - 2 - δ) / max 2 ‖p.2‖ : ℝ) • p.2) = p
  rw [hg, div_self (radialDen_pos p).ne', one_smul]

/-- The inner annulus runs the given contraction backwards from time one
at the original tube wall to time zero at the interface with the rake. -/
def prototypeCollapseTime (δ : ℝ) (p : PrototypeAmbient) : unitInterval :=
  ⟨min 1 (max 0 (1 - (‖p.2‖ - 2) / (δ / 2))),
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩

theorem continuous_prototypeCollapseTime (δ : ℝ) : Continuous (prototypeCollapseTime δ) :=
  (continuous_const.min (continuous_const.max
    (continuous_const.sub ((continuous_snd.norm.sub continuous_const).div_const _)))).subtype_mk _

theorem prototypeCollapseTime_one {δ : ℝ} (hδ : 0 < δ) {p : PrototypeAmbient}
    (hp : ‖p.2‖ ≤ 2) : prototypeCollapseTime δ p = 1 := by
  apply Subtype.ext
  change min 1 (max 0 (1 - (‖p.2‖ - 2) / (δ / 2))) = 1
  exact min_eq_left (le_max_of_le_right
    (by linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) (show 0 ≤ δ / 2 by linarith)]))

theorem prototypeCollapseTime_zero {δ : ℝ} (hδ : 0 < δ) {p : PrototypeAmbient}
    (hp : ‖p.2‖ = 2 + δ / 2) : prototypeCollapseTime δ p = 0 := by
  apply Subtype.ext
  change min 1 (max 0 (1 - (‖p.2‖ - 2) / (δ / 2))) = 0
  have h : ‖p.2‖ - 2 = δ / 2 := by linarith
  rw [h,div_self (show δ / 2 ≠ 0 by positivity)]
  norm_num

theorem prototypeCollapseTime_annulus {δ : ℝ} (hδ : 0 < δ) {p : PrototypeAmbient}
    (hp : 2 ≤ ‖p.2‖) (hq : ‖p.2‖ ≤ 2 + δ / 2) :
    (prototypeCollapseTime δ p : ℝ) = 1 - (‖p.2‖ - 2) / (δ / 2) := by
  change min 1 (max 0 _) = _
  have hd : 0 < δ / 2 := by positivity
  have ha : 0 ≤ (‖p.2‖ - 2) / (δ / 2) := div_nonneg (sub_nonneg.mpr hp) hd.le
  have hb : (‖p.2‖ - 2) / (δ / 2) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  rw [max_eq_right (by linarith : 0 ≤ 1 - (‖p.2‖ - 2) / (δ / 2)),
    min_eq_right (by linarith : 1 - (‖p.2‖ - 2) / (δ / 2) ≤ 1)]

end Poincare4D.ActualDesignDatum
