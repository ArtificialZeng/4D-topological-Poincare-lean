import GPLRow3InwardRoundingRead

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff

namespace Poincare4D.A9X
open Thm51Rows34

def capScale (r : ℝ) : ℝ := (7 / 8) * r⁻¹

def capPhase (β : S1) (r : ℝ) : ℂ := (β : ℂ) * (Circle.exp (r - 7 / 8) : ℂ)

def capModel (β : S1) (z : ℂ) : ℂ × ℂ :=
  (capScale ‖z‖ • z, capPhase β ‖z‖)

private theorem radius_smooth {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z :=
  ContDiffAt.norm ℂ contDiffAt_id hz

private theorem scale_smooth {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ∞ capScale r :=
  contDiffAt_const.mul (contDiffAt_id.inv hr)

private theorem phase_smooth (β : S1) : ContDiff ℝ ∞ (capPhase β) := by
  have he : ContDiff ℝ ∞ (fun θ : ℝ => (Circle.exp θ : ℂ)) := by
    simp only [Circle.coe_exp]
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  exact contDiff_const.mul (he.comp (contDiff_id.sub contDiff_const))

theorem capModel_smooth (β : S1) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (capModel β) z :=
  (((scale_smooth (norm_ne_zero_iff.mpr hz)).comp z (radius_smooth hz)).smul contDiffAt_id).prodMk
    ((phase_smooth β).contDiffAt.comp z (radius_smooth hz))

private theorem phaseDerivative (β : S1) (r : ℝ) :
    HasDerivAt (capPhase β)
      ((β : ℂ) * ((Circle.exp (r - 7 / 8) : ℂ) * Complex.I)) r := by
  let θ : ℝ := r - 7 / 8
  have he : HasDerivAt (fun y : ℝ => (Circle.exp y : ℂ))
      ((Circle.exp θ : ℂ) * Complex.I) θ := by
    simpa only [Circle.coe_exp, id, Function.comp_def, one_mul] using
      (((Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp (θ : ℂ)
        ((hasDerivAt_id (θ : ℂ)).mul_const Complex.I)).comp_ofReal)
  have h := (he.scomp r ((hasDerivAt_id r).sub_const (7 / 8))).const_mul (β : ℂ)
  change HasDerivAt (fun x : ℝ => (β : ℂ) * (Circle.exp (x - 7 / 8) : ℂ)) _ r
  simpa only [θ, one_smul, id_eq, Function.comp_def] using h

/-- The phase forces radial velocity to vanish if the derivative vanishes.
The first coordinate then forces the whole velocity to vanish. -/
theorem capModel_rank (β : S1) {z : ℂ} (hz : z ≠ 0) :
    Function.Injective (fderiv ℝ (capModel β) z) := by
  let ρ : ℝ := ‖z‖
  let d : ℂ →L[ℝ] ℝ := fderiv ℝ (fun w : ℂ => ‖w‖) z
  let L : ℝ →L[ℝ] ℝ := fderiv ℝ capScale ρ
  let w : ℂ := (β : ℂ) * ((Circle.exp (ρ - 7 / 8) : ℂ) * Complex.I)
  have hρ : 0 < ρ := norm_pos_iff.mpr hz
  have hn : HasFDerivAt (fun x : ℂ => ‖x‖) d z :=
    ((radius_smooth hz).differentiableAt (by simp)).hasFDerivAt
  have hs : HasFDerivAt capScale L ρ :=
    ((scale_smooth hρ.ne').differentiableAt (by simp)).hasFDerivAt
  have he : HasDerivAt (capPhase β) w ρ := phaseDerivative β ρ
  have h₁ := (hs.comp z hn).smul (hasFDerivAt_id (𝕜 := ℝ) z)
  have h₂ := he.hasFDerivAt.comp z hn
  have hD : fderiv ℝ (capModel β) z =
      (capScale ρ • ContinuousLinearMap.id ℝ ℂ + (L.comp d).smulRight z).prod
        (((ContinuousLinearMap.id ℝ ℝ).smulRight w).comp d) :=
    (h₁.prodMk h₂).fderiv
  have hunit (x : S1) : (x : ℂ) ≠ 0 := by
    exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x.property]; exact one_ne_zero)
  have hw : w ≠ 0 := mul_ne_zero (hunit β) (mul_ne_zero (hunit _) Complex.I_ne_zero)
  have hspos : capScale ρ ≠ 0 := by
    exact mul_ne_zero (by norm_num) (inv_ne_zero hρ.ne')
  rw [hD]
  apply (injective_iff_map_eq_zero _).mpr
  intro q hq
  have hq₂ : d q • w = 0 := congrArg Prod.snd hq
  have hqzero : d q = 0 := (smul_eq_zero.mp hq₂).resolve_right hw
  have hq₁ : capScale ρ • q + L (d q) • z = 0 := congrArg Prod.fst hq
  rw [hqzero, map_zero, zero_smul, add_zero] at hq₁
  exact (smul_eq_zero.mp hq₁).resolve_left hspos

end Poincare4D.A9X
