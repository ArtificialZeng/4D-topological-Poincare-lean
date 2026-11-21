import I5XCollarDegenerate

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Metric Topology
open scoped ContDiff

namespace Poincare4D.H1.Handle.I5X

def collarDirection (z : Disk 2) : Disk 2 := ‖z‖⁻¹ • z

theorem collarDirection_mem_sphere {z : Disk 2} (hz : z ≠ 0) :
    collarDirection z ∈ sphere 0 1 := by
  have hp := norm_pos_iff.mpr hz
  rw [mem_sphere_zero_iff_norm]
  change ‖‖z‖⁻¹ • z‖ = 1
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']

theorem collarDirection_eq_self {z : Disk 2} (hz : z ∈ sphere 0 1) :
    collarDirection z = z := by
  simp [collarDirection,mem_sphere_zero_iff_norm.mp hz]

theorem collarDirection_smooth :
    ContDiffOn ℝ ∞ collarDirection ({0} : Set (Disk 2))ᶜ := by
  intro z hz
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  exact (((contDiffAt_norm ℝ hz).inv hn).smul contDiffAt_id).contDiffWithinAt

/-- Normalization has identity derivative on tangent vectors of the unit
sphere, expressed by annihilation under the derivative of the squared norm. -/
theorem collarDirection_tangent_derivative {z v : Disk 2}
    (hz : z ∈ sphere 0 1) (hv : fderiv ℝ (fun w : Disk 2 => ‖w‖ ^ 2) z v = 0) :
    fderiv ℝ collarDirection z v = v := by
  have hz₁ := mem_sphere_zero_iff_norm.mp hz
  have hz₀ : z ≠ 0 := by
    intro h
    simp [h] at hz₁
  have hsq : ContDiff ℝ ∞ (fun w : Disk 2 => ‖w‖ ^ 2) := contDiff_norm_sq ℝ
  have hnorm : ContDiffAt ℝ ∞ (fun w : Disk 2 => ‖w‖) z := contDiffAt_norm ℝ hz₀
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz₀
  have hinv : DifferentiableAt ℝ (fun w : Disk 2 => ‖w‖⁻¹) z :=
    (hnorm.inv hn).differentiableAt (by simp)
  have hInv : fderiv ℝ (fun w : Disk 2 => ‖w‖⁻¹) z v = 0 := by
    let s (t : ℝ) := (Real.sqrt t)⁻¹
    have hs : DifferentiableAt ℝ s (‖z‖ ^ 2) := by
      rw [hz₁,one_pow]
      change DifferentiableAt ℝ (Real.sqrt)⁻¹ (1 : ℝ)
      have hS : ContDiffAt ℝ ∞ Real.sqrt (1 : ℝ) := contDiffAt_id.sqrt (by norm_num)
      exact (hS.inv (by norm_num)).differentiableAt (by simp)
    have heq : (fun w : Disk 2 => ‖w‖⁻¹) = s ∘ (fun w => ‖w‖ ^ 2) := by
      funext w
      simp [s,Real.sqrt_sq, norm_nonneg]
    rw [heq,fderiv_comp z hs (hsq.differentiable (by simp) z)]
    change fderiv ℝ s (‖z‖ ^ 2) (fderiv ℝ (fun w : Disk 2 => ‖w‖ ^ 2) z v) = 0
    rw [hv,map_zero]
  change fderiv ℝ ((fun w : Disk 2 => ‖w‖⁻¹) • (id : Disk 2 → Disk 2)) z v = v
  rw [fderiv_smul hinv differentiableAt_id]
  simp [hInv,hz₁]

/-- A bounded clock whose only zero is at the boundary and whose derivative
in the radial direction is positive there. -/
def collarClock (d : ℝ) (z : Disk 2) : ℝ :=
  d * ((‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1))

theorem collarClock_smooth (d : ℝ) : ContDiff ℝ ∞ (collarClock d) := by
  have hs : ContDiff ℝ ∞ (fun z : Disk 2 => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  exact contDiff_const.mul ((hs.sub contDiff_const).div (hs.add contDiff_const)
    (fun _ => by positivity))

theorem collarClock_abs_le {d : ℝ} (hd : 0 ≤ d) (z : Disk 2) : |collarClock d z| ≤ d := by
  have hpos : 0 < ‖z‖ ^ 2 + 1 := by positivity
  have hdiv : |(‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1)| ≤ 1 := by
    rw [abs_le]
    constructor
    · apply (le_div_iff₀ hpos).mpr
      nlinarith [sq_nonneg ‖z‖]
    · apply (div_le_iff₀ hpos).mpr
      linarith
  change |d * ((‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1))| ≤ d
  rw [abs_mul,abs_of_nonneg hd]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiv hd

theorem collarClock_eq_zero_iff {d : ℝ} (hd : d ≠ 0) {z : Disk 2} :
    collarClock d z = 0 ↔ z ∈ sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hn : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  simp only [collarClock,mul_eq_zero,hd,false_or,div_eq_zero_iff,hn,or_false]
  constructor
  · intro h
    nlinarith [norm_nonneg z]
  · intro hz
    rw [hz]
    norm_num

theorem collarClock_fderiv_at_sphere (d : ℝ) {z : Disk 2} (hz : z ∈ sphere 0 1) :
    fderiv ℝ (collarClock d) z =
      (d / 2) • fderiv ℝ (fun w : Disk 2 => ‖w‖ ^ 2) z := by
  let f := fun t : ℝ => d * ((t - 1) / (t + 1))
  have h₁ : HasDerivAt (fun t : ℝ => t - 1) 1 1 := (hasDerivAt_id 1).sub_const 1
  have h₂ : HasDerivAt (fun t : ℝ => t + 1) 1 1 := (hasDerivAt_id 1).add_const 1
  have hf : HasDerivAt f (d/2) 1 := by
    convert ((h₁.div h₂ (by norm_num)).const_mul d) using 1
    norm_num
    ring
  have hz₁ := mem_sphere_zero_iff_norm.mp hz
  have he := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hh : HasFDerivAt (collarClock d) ((d/2) • (2 • innerSL ℝ z)) z := by
    change HasFDerivAt (f ∘ (fun w : Disk 2 => ‖w‖ ^ 2)) _ z
    exact (show HasDerivAt f (d/2) (‖z‖ ^ 2) by simpa [hz₁] using hf).comp_hasFDerivAt z he
  exact hh.fderiv.trans (congrArg ((d/2) • ·) he.fderiv.symm)

theorem collarClock_radial (d : ℝ) {z : Disk 2} (hz : z ∈ sphere 0 1) :
    fderiv ℝ (collarClock d) z z = d := by
  rw [collarClock_fderiv_at_sphere d hz,fderiv_norm_sq_apply]
  simp [mem_sphere_zero_iff_norm.mp hz]

end Poincare4D.H1.Handle.I5X
