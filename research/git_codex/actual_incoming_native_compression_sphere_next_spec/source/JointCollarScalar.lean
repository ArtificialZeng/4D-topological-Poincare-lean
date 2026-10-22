import JointCollarTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIncomingJointCollar
open Set Metric Function Filter Topology
open scoped Manifold ContDiff

@[simp] theorem phase_norm (t:ℝ) : ‖phase t‖=1 :=
  Complex.norm_exp_ofReal_mul_I t

@[simp] theorem phase_zero : phase 0=1 := by simp [phase]

theorem phase_smooth : ContDiff ℝ ∞ phase := by
  unfold phase
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff).mul contDiff_const)

theorem phaseBump_zero {ε:ℝ} (hε:0<ε) {z:ℂ}
    (hz:ε/2≤|‖z‖-1|) : phaseBump ε z=0 := by
  by_contra h
  have hh := NativeImmersedCap.bump_ne_zero_bounds (η:=ε/8) (r:=‖z‖) (by positivity) h
  linarith

theorem phaseBump_one {ε:ℝ} (hε:0<ε) {z:ℂ}
    (hz:|‖z‖-1|≤ε/4) : phaseBump ε z=1 := by
  exact NativeImmersedCap.bump_eq_one (by positivity) (by linarith)

theorem phaseBump_smooth {ε:ℝ} (hε:0<ε) (hsmall:ε<1/4) :
    ContDiff ℝ ∞ (phaseBump ε) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz:z=0
  · subst z
    have hO:IsOpen {w:ℂ | ‖w‖<1/2} := isOpen_lt continuous_norm continuous_const
    have heq : phaseBump ε =ᶠ[𝓝 (0:ℂ)] fun _=>0 := by
      filter_upwards [hO.mem_nhds (by norm_num)] with w hw
      apply phaseBump_zero hε
      have hh:1-‖w‖≤|‖w‖-1| := by simpa using neg_le_abs (‖w‖-1)
      linarith
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · have hs:ContDiff ℝ ∞ (fun r:ℝ=>NativeImmersedCap.bump (ε/8) r) := by
      unfold NativeImmersedCap.bump
      have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
      fun_prop
    exact hs.contDiffAt.comp z (contDiffAt_norm ℝ hz)

theorem phase_separated {δ:ℝ} (hδ:0<δ) (hδπ:δ<Real.pi) :
    phase δ ≠ phase (2*Real.pi-δ) := by
  intro heq
  have hh := congrArg Complex.im heq
  change (Complex.exp ((δ:ℂ)*Complex.I)).im=
    (Complex.exp (((2*Real.pi-δ:ℝ):ℂ)*Complex.I)).im at hh
  rw [Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im] at hh
  have hn:Real.sin (2*Real.pi-δ) = -Real.sin δ := by
    rw [Real.sin_sub,Real.sin_two_pi,Real.cos_two_pi]
    ring
  rw [hn] at hh
  have hp:=Real.sin_pos_of_pos_of_lt_pi hδ hδπ
  linarith
end Poincare4D.ActualIncomingJointCollar
