import SBA5R4PortRecordBridge
/- Point-dependent polar inverse argument adapted from read-only PCTS.PCTSPortInverse;
   that module is not importable on this scope's prepared path. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead
open BoundaryPeriodicLocal (epsilon phaseConstant)
open GlobalSelfPlumbing (Ambient)

theorem derivative_invertible_of_left {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : E → F} {g : F → E} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    (hl : g ∘ f =ᶠ[𝓝 x] id) : (fderiv ℝ f x).IsInvertible := by
  let A := fderiv ℝ f x
  let B := fderiv ℝ g (f x)
  have hh : HasFDerivAt (g ∘ f) (B.comp A) x :=
    (hg.differentiableAt (by simp)).hasFDerivAt.comp x ((hf.differentiableAt (by simp)).hasFDerivAt)
  have hBA : B.comp A = ContinuousLinearMap.id ℝ E :=
    (hh.congr_of_eventuallyEq hl.symm).unique (hasFDerivAt_id x)
  have hinj : Function.Injective A := by
    intro u v h
    have he := congrArg B h
    change (B.comp A) u = (B.comp A) v at he
    simpa only [hBA,ContinuousLinearMap.id_apply] using he
  let e := (LinearMap.linearEquivOfInjective (A : E →ₗ[ℝ] F) hinj hdim).toContinuousLinearEquiv
  exact ⟨e,ContinuousLinearMap.ext fun _ => rfl⟩

def diskRead (negative : Bool) (c : ℂ) (a b : ℝ) (x : Ambient) : Ambient :=
  (⟨‖x.1-c‖,‖x.2‖⟩,⟨argAt a (x.1-c),argAt b x.2+epsilon negative*argAt a (x.1-c)-phaseConstant negative⟩)

theorem diskRead_left (negative : Bool) (c : ℂ) (a b : ℝ) (y : Ambient)
    (hr : 0 < y.1.re) (hρ : 0 < y.1.im)
    (ha : |y.2.re-a| < Real.pi) (hb : |jTheta negative y-b| < Real.pi) :
    diskRead negative c a b (jDisk negative c y) = y := by
  have hα : argAt a (y.1.re • expI y.2.re) = y.2.re := argAt_polar hr ha
  have hβ : argAt b (y.1.im • expI (jTheta negative y)) = jTheta negative y := argAt_polar hρ hb
  simp only [diskRead,jDisk,add_sub_cancel_left]
  change (⟨‖y.1.re • expI y.2.re‖,‖y.1.im • expI (jTheta negative y)‖⟩,
    ⟨argAt a (y.1.re • expI y.2.re),argAt b (y.1.im • expI (jTheta negative y))+
      epsilon negative*argAt a (y.1.re • expI y.2.re)-phaseConstant negative⟩) = y
  rw [hα,hβ]
  simp only [norm_smul,Real.norm_eq_abs,norm_expI,mul_one,abs_of_pos hr,abs_of_pos hρ]
  apply Prod.ext
  · exact Complex.ext rfl rfl
  · apply Complex.ext
    · rfl
    · dsimp [jTheta]; ring

theorem diskRead_smooth (negative : Bool) (c : ℂ) (a b : ℝ) (x : Ambient)
    (h₁ : (x.1-c)*(Circle.exp (-a) : ℂ) ∈ Complex.slitPlane)
    (h₂ : x.2*(Circle.exp (-b) : ℂ) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (diskRead negative c a b) x := by
  have hn₁ : x.1-c ≠ 0 := fun h => Complex.slitPlane_ne_zero h₁ (by rw [h,zero_mul])
  have hn₂ : x.2 ≠ 0 := fun h => Complex.slitPlane_ne_zero h₂ (by rw [h,zero_mul])
  have hbase : ContDiffAt ℝ ∞ (fun x : Ambient => x.1-c) x := contDiffAt_fst.sub contDiffAt_const
  have hnorm₁ := (contDiffAt_norm ℝ hn₁).comp x hbase
  have hnorm₂ : ContDiffAt ℝ ∞ (fun z : Ambient => ‖z.2‖) x :=
    (contDiffAt_norm ℝ hn₂).comp x contDiffAt_snd
  have harg₁ := (cda_argAt a h₁).comp x hbase
  have harg₂ := (cda_argAt b h₂).comp x contDiffAt_snd
  exact (cda_complexMk hnorm₁ hnorm₂).prodMk
    (cda_complexMk harg₁ ((harg₂.add (contDiffAt_const.mul harg₁)).sub contDiffAt_const))

theorem disk_derivative_invertible (negative : Bool) (c : ℂ) (y : Ambient)
    (hr : 0 < y.1.re) (hρ : 0 < y.1.im) : (fderiv ℝ (jDisk negative c) y).IsInvertible := by
  let a := y.2.re
  let b := jTheta negative y
  have h₁ : ((jDisk negative c y).1-c)*(Circle.exp (-a) : ℂ) ∈ Complex.slitPlane := by
    change (c+y.1.re • expI y.2.re-c)*(Circle.exp (-a) : ℂ) ∈ Complex.slitPlane
    rw [add_sub_cancel_left]
    exact SBase.polar_slit hr (by simp [a,Real.pi_pos])
  have h₂ : (jDisk negative c y).2*(Circle.exp (-b) : ℂ) ∈ Complex.slitPlane :=
    SBase.polar_slit hρ (by simp [b,jTheta,Real.pi_pos])
  apply derivative_invertible_of_left (by rfl) (contDiff_jDisk negative c).contDiffAt
    (diskRead_smooth negative c a b (jDisk negative c y) h₁ h₂)
  have hα : Continuous (fun z : Ambient => |z.2.re-a|) := by fun_prop
  have hβ : Continuous (fun z : Ambient => |jTheta negative z-b|) := by unfold jTheta; fun_prop
  filter_upwards [(isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).mem_nhds hr,
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).mem_nhds hρ,
    (isOpen_lt hα continuous_const).mem_nhds (show |y.2.re-a| < Real.pi by simp [a,Real.pi_pos]),
    (isOpen_lt hβ continuous_const).mem_nhds (show |jTheta negative y-b| < Real.pi by simp [b,jTheta,Real.pi_pos])]
    with z hz₁ hz₂ hza hzb
  exact diskRead_left negative c a b z hz₁ hz₂ hza hzb
end Poincare4D.SBA5.R4
