import PCTSEdgePreflight

noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open BoundaryPeriodicLocal (epsilon phaseConstant)
open GlobalSelfPlumbing (Ambient)

/-- The port inverse with angular centers chosen at the actual point, rather than fixed pi/2. -/
def portRead (negative : Bool) (c : ℂ) (a b : ℝ) (x : Ambient) : Ambient :=
  let p := polarCoords a b (x-(c,0))
  (⟨p.1,p.2.1⟩,⟨p.2.2.1,p.2.2.2+epsilon negative*p.2.2.1-phaseConstant negative⟩)

theorem portRead_left (negative : Bool) (c : ℂ) (a b : ℝ) (y : Ambient)
    (hr : 0 < y.1.re) (hρ : 0 < y.1.im)
    (ha : |y.2.re-a| < Real.pi) (hb : |jTheta negative y-b| < Real.pi) :
    portRead negative c a b (jDisk negative c y) = y := by
  have hα : argAt a (y.1.re • expI y.2.re) = y.2.re := argAt_polar hr ha
  have hβ : argAt b (y.1.im • expI (jTheta negative y)) = jTheta negative y := argAt_polar hρ hb
  simp only [portRead,polarCoords,jDisk,Prod.fst_sub,Prod.snd_sub,add_sub_cancel_left,sub_zero]
  change (⟨‖y.1.re • expI y.2.re‖,‖y.1.im • expI (jTheta negative y)‖⟩,
    ⟨argAt a (y.1.re • expI y.2.re),argAt b (y.1.im • expI (jTheta negative y))+
      epsilon negative*argAt a (y.1.re • expI y.2.re)-phaseConstant negative⟩) = y
  rw [hα,hβ]
  simp only [norm_smul,Real.norm_eq_abs,norm_expI,mul_one,abs_of_pos hr,abs_of_pos hρ]
  apply Prod.ext
  · exact Complex.ext rfl rfl
  · apply Complex.ext
    · rfl
    · dsimp [jTheta]
      ring

theorem portRead_smooth (negative : Bool) (c : ℂ) (a b : ℝ) (x : Ambient)
    (hx : x-(c,0) ∈ phaseDom a b) : ContDiffAt ℝ ∞ (portRead negative c a b) x := by
  have hp := (cda_polarCoords hx).comp x (contDiffAt_id.sub contDiffAt_const)
  exact (cda_complexMk hp.fst hp.snd.fst).prodMk
    (cda_complexMk hp.snd.snd.fst ((hp.snd.snd.snd.add (contDiffAt_const.mul hp.snd.snd.fst)).sub contDiffAt_const))

/-- The actual disk polar map has invertible derivative at all positive-radii points.
No global angular window is assumed. -/
theorem jDisk_invertible (negative : Bool) (c : ℂ) (y : Ambient)
    (hr : 0 < y.1.re) (hρ : 0 < y.1.im) : (fderiv ℝ (jDisk negative c) y).IsInvertible := by
  let a := y.2.re
  let b := jTheta negative y
  have hx : jDisk negative c y-(c,0) ∈ phaseDom a b := by
    simp only [phaseDom,mem_ofPred_eq,jDisk,Prod.fst_sub,Prod.snd_sub,add_sub_cancel_left,sub_zero]
    change y.1.re • expI y.2.re * (Circle.exp (-a) : ℂ) ∈ Complex.slitPlane ∧
      y.1.im • expI (jTheta negative y) * (Circle.exp (-b) : ℂ) ∈ Complex.slitPlane
    exact ⟨polar_slit hr (by simp [a,Real.pi_pos]),polar_slit hρ (by simp [b,Real.pi_pos])⟩
  apply invertible_of_local_left (by rfl) (contDiff_jDisk negative c).contDiffAt
    (portRead_smooth negative c a b (jDisk negative c y) hx)
  have hα : Continuous (fun z : Ambient => |z.2.re-a|) := by fun_prop
  have hβ : Continuous (fun z : Ambient => |jTheta negative z-b|) := by unfold jTheta; fun_prop
  filter_upwards [(isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).mem_nhds hr,
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).mem_nhds hρ,
    (isOpen_lt hα continuous_const).mem_nhds (show |y.2.re-a| < Real.pi by simp [a,Real.pi_pos]),
    (isOpen_lt hβ continuous_const).mem_nhds (show |jTheta negative y-b| < Real.pi by simp [b,Real.pi_pos])]
    with z hz₁ hz₂ hza hzb
  exact portRead_left negative c a b z hz₁ hz₂ hza hzb

end PCTS
end Poincare4D.ParentCollarLead
