import GenuineTorusFinite

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapGenuineTorusCount
open Set Function Filter Metric Topology
open ActualIntegerFrequencyTwistPatch EndpointFlatTwistStrip
open ActualCurvedTorusPhaseReduction
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid

/-- Translation uses equality in Circle itself, without any global argument inverse. -/
theorem phaseLift_translation_eq (beta : ℂ) (epsilon s t v : ℝ)
    (h : Circle.exp s=Circle.exp t) :
    (fun w : Plane => phaseLift beta epsilon (w+(s,v))) =
      (fun w : Plane => phaseLift beta epsilon (w+(t,v))) := by
  funext w
  change phaseLift beta epsilon (w.1+s,w.2+v)=phaseLift beta epsilon (w.1+t,w.2+v)
  rw [phaseLift_exp,phaseLift_exp,Circle.exp_add,Circle.exp_add,h]

theorem phaseLift_shift_derivative (beta : ℂ) (epsilon : ℝ) (a : Plane) :
    HasFDerivAt (fun w : Plane => phaseLift beta epsilon (w+a))
      (fderiv ℝ (phaseLift beta epsilon) a) 0 := by
  have hd := ((phaseLift_smooth beta epsilon).differentiable (by simp) a).hasFDerivAt
  have hd0 : HasFDerivAt (phaseLift beta epsilon)
      (fderiv ℝ (phaseLift beta epsilon) a) (0+a) := by
    simpa only [zero_add] using hd
  have hh := hd0.comp (0 : Plane) ((hasFDerivAt_id (0 : Plane)).add_const a)
  simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using hh

theorem phaseLift_fderiv_circle_eq (beta : ℂ) (epsilon s t v : ℝ)
    (h : Circle.exp s=Circle.exp t) :
    fderiv ℝ (phaseLift beta epsilon) (s,v)=
      fderiv ℝ (phaseLift beta epsilon) (t,v) := by
  have hs := phaseLift_shift_derivative beta epsilon (s,v)
  have ht := phaseLift_shift_derivative beta epsilon (t,v)
  rw [phaseLift_translation_eq beta epsilon s t v h] at hs
  exact hs.unique ht

def clockScalar (m : ℤ) (u : ℝ) : ℝ := 2*Real.pi*(m : ℝ)*deriv flatTime u
def sourceClock (m : ℤ) (q : Plane) : Plane := (angle_m m q.1,q.2)
def clockLinear (k : ℝ) : Plane →L[ℝ] Plane :=
  (k • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
def clockLinearInverse (k : ℝ) : Plane →L[ℝ] Plane :=
  (k⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem clockLinear_isInvertible (k : ℝ) (hk : k≠0) : (clockLinear k).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := clockLinearInverse k)
  · apply ContinuousLinearMap.ext
    intro w
    apply Prod.ext <;> simp [clockLinear,clockLinearInverse,hk]
  · apply ContinuousLinearMap.ext
    intro w
    apply Prod.ext <;> simp [clockLinear,clockLinearInverse,hk]

theorem sourceClock_hasFDerivAt (m : ℤ) (q : Plane) :
    HasFDerivAt (sourceClock m) (clockLinear (clockScalar m q.1)) q := by
  have hu : HasFDerivAt (fun z : Plane => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst
  have ht : HasFDerivAt (fun z : Plane => angle_m m z.1)
      (clockScalar m q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    convert ((flatTime_smooth.differentiable (by norm_num) q.1).hasDerivAt.comp_hasFDerivAt q hu).const_mul
      (2*Real.pi*(m : ℝ)) using 1
    all_goals ext
    all_goals simp [angle_m,clockScalar]
  exact ht.prodMk hasFDerivAt_snd

theorem sourceClock_derivative_isInvertible (m : ℤ) (u : ℝ)
    (hm : m≠0) (hu : 0<deriv flatTime u) : (clockLinear (clockScalar m u)).IsInvertible := by
  have hmr : (m : ℝ)≠0 := by exact_mod_cast hm
  apply clockLinear_isInvertible
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hmr) (ne_of_gt hu)

end Poincare4D.ActualUnitCapGenuineTorusCount
