import RadialShellTarget
import RadialCollarHomeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualParametricRadialShell
open Set Function Filter Metric Topology
open PositiveRadialCompactCollar

def direction (w : ℂ) : Circle :=
  if hw : w=0 then 1 else
    ⟨‖w‖⁻¹ • w,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)])⟩

theorem norm_smul_direction (w : ℂ) : ‖w‖ • (direction w:ℂ)=w := by
  by_cases hw : w=0
  · simp [hw]
  · simp [direction,hw,norm_ne_zero_iff.mpr hw]

theorem norm_smul_circle (r : ℝ) (hr : 0≤r) (u : Circle) : ‖r • (u:ℂ)‖=r := by
  simp [Real.norm_of_nonneg hr]

theorem direction_smul_circle (r : ℝ) (hr : 0<r) (u : Circle) :
    direction (r • (u:ℂ))=u := by
  have hw : r • (u:ℂ)≠0 := smul_ne_zero (ne_of_gt hr) u.coe_ne_zero
  apply Circle.ext
  simp only [direction,dite_eq_right hw]
  rw [norm_smul_circle r hr.le u,smul_smul,inv_mul_cancel₀ (ne_of_gt hr),one_smul]

theorem direction_continuousAt {w : ℂ} (hw : w≠0) : ContinuousAt direction w := by
  apply tendsto_subtype_rng.mpr
  have hc : ContinuousAt (fun z : ℂ => ‖z‖⁻¹ • z) w :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hw)).smul continuousAt_id
  have he : (fun z : ℂ => (direction z:ℂ)) =ᶠ[𝓝 w] (fun z => ‖z‖⁻¹ • z) := by
    filter_upwards [eventually_ne_nhds hw] with z hz
    simp [direction,hz]
  rw [show (direction w:ℂ)=‖w‖⁻¹ • w by simp [direction,hw]]
  exact hc.tendsto.congr' he.symm

def radialLift (p : Circle → Parameters) (w : ℂ) : ℂ :=
  radial (p (direction w)) ‖w‖ • (direction w:ℂ)

@[simp] theorem radialLift_zero (p : Circle → Parameters) : radialLift p 0=0 := by
  simp [radialLift]

theorem radialLift_norm (p : Circle → Parameters) (w : ℂ) :
    ‖radialLift p w‖=radial (p (direction w)) ‖w‖ := by
  simp only [radialLift,norm_smul,Circle.norm_coe,mul_one]
  exact Real.norm_of_nonneg (radial_nonneg _ (norm_nonneg w))

theorem radial_pos (p : Parameters) {r : ℝ} (hr : 0<r) : 0<radial p r := by
  have hn : radial p r≠0 := by
    intro he
    have heq : radial p r=radial p 0 := he.trans (radial_zero p).symm
    exact (ne_of_gt hr) ((realHomeomorph p).injective heq)
  exact lt_of_le_of_ne (radial_nonneg p hr.le) hn.symm

theorem radialLift_swap_left (p : Circle → Parameters) (w : ℂ) :
    radialLift (fun u => (p u).swap) (radialLift p w)=w := by
  by_cases hw : w=0
  · simp [hw]
  let u := direction w
  let s := radial (p u) ‖w‖
  have hs : 0<s := radial_pos (p u) (norm_pos_iff.mpr hw)
  change radialLift (fun u => (p u).swap) (s • (u:ℂ))=w
  rw [radialLift,direction_smul_circle s hs u,norm_smul_circle s hs.le u]
  change radial (p u).swap (radial (p u) ‖w‖) • (u:ℂ)=w
  rw [radial_swap_left]
  exact norm_smul_direction w

theorem radialLift_swap_right (p : Circle → Parameters) (w : ℂ) :
    radialLift p (radialLift (fun u => (p u).swap) w)=w := by
  simpa only [Parameters.swap_swap] using radialLift_swap_left (fun u => (p u).swap) w

theorem radialLift_ray (p : Circle → Parameters) (u : Circle) (r : ℝ) (hr : 0≤r) :
    radialLift p (r • (u:ℂ))=radial (p u) r • (u:ℂ) := by
  rcases eq_or_lt_of_le hr with hr|hr
  · subst r
    simp
  · rw [radialLift,direction_smul_circle r hr u,norm_smul_circle r hr.le u]

theorem radialLift_fixed (p : Circle → Parameters) (w : ℂ)
    (hw : (p (direction w)).outer≤‖w‖) : radialLift p w=w := by
  rw [radialLift,radial_fixed _ hw]
  exact norm_smul_direction w

theorem mapsTo_closedBall_of_fixed_outside {f : ℂ → ℂ} (hf : Injective f)
    (R : ℝ) (hfix : ∀ w,R≤‖w‖ → f w=w) :
    MapsTo f (closedBall (0:ℂ) R) (closedBall (0:ℂ) R) := by
  intro w hw
  apply mem_closedBall_zero_iff.mpr
  by_contra hh
  have he : f (f w)=f w := hfix (f w) (le_of_lt (lt_of_not_ge hh))
  have hEq : f w=w := hf he
  exact hh (hEq.symm ▸ mem_closedBall_zero_iff.mp hw)

end Poincare4D.ActualParametricRadialShell
#print axioms Poincare4D.ActualParametricRadialShell.radialLift_swap_left
