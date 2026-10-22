import StripDifferential
import StripIncidence

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualBoundaryTwistStrip

theorem crossing_normal_derivative (a b : ℝ) :
    fderiv ℝ normalModel pCross (a,b)=(-Real.pi*a,b/2) := by
  rw [normal_fderiv]
  dsimp [pCross]
  rw [angle_quarter,Real.sin_pi_div_two,Real.cos_pi_div_two]
  ext <;> ring

theorem crossing_normal_bijective : Bijective (fderiv ℝ normalModel pCross) := by
  constructor
  · intro p q h
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    rw [crossing_normal_derivative,crossing_normal_derivative] at ha hb
    apply Prod.ext
    · exact mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_ne_zero) ha
    · dsimp at hb
      linarith
  · rintro ⟨a,b⟩
    refine ⟨(-a/Real.pi,2*b),?_⟩
    rw [crossing_normal_derivative]
    ext <;> dsimp <;> field_simp

theorem bottom_value (u : ℝ) : stripModel (u,0)=![u,0,0,0] := by
  ext i
  fin_cases i <;> simp [stripModel]

theorem vertical_values (v : ℝ) :
    stripModel (0,v)=baseline (0,v) ∧ stripModel (1,v)=baseline (1,v) := by
  constructor <;> ext i <;> fin_cases i <;> simp [stripModel,baseline]

theorem bottom_normal_derivative (u : ℝ) : fderiv ℝ normalModel (u,0) (0,1)=
    (Real.cos (2*Real.pi*u),-Real.sin (2*Real.pi*u)/2) := by
  rw [normal_fderiv]
  ext
  all_goals simp
  all_goals ring

theorem bottom_normal_nonzero (u : ℝ) : fderiv ℝ normalModel (u,0) (0,1)≠0 := by
  rw [bottom_normal_derivative]
  intro h
  have hc : Real.cos (2*Real.pi*u)=0 := congrArg Prod.fst h
  have hs : Real.sin (2*Real.pi*u)=0 := by
    have hz := congrArg Prod.snd h
    dsimp at hz
    linarith
  have hid := Real.sin_sq_add_cos_sq (2*Real.pi*u)
  norm_num [hc,hs] at hid

theorem vertical_u_derivative (v : ℝ) :
    (fderiv ℝ stripModel (0,v) (1,0)) 1=2*Real.pi*v ∧
    (fderiv ℝ stripModel (1,v) (1,0)) 1=2*Real.pi*v := by
  constructor <;> rw [strip_fderiv] <;> simp

theorem baseline_smooth : ContDiff ℝ ∞ baseline := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [baseline] <;> fun_prop

theorem baseline_second_derivative (p w : Plane) : (fderiv ℝ baseline p w) 1=0 := by
  have hb := ((baseline_smooth.differentiable (by simp)) p).hasFDerivAt
  let L : Four→L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have h := L.hasFDerivAt.comp p hb
  have hz : HasFDerivAt (fun _ : Plane=>(0:ℝ)) (L.comp (fderiv ℝ baseline p)) p := by
    convert h using 1
    all_goals ext
    all_goals simp [L,baseline]
  have heq := hz.unique (hasFDerivAt_const (0:ℝ) p)
  have hv := congrArg (fun A : Plane→L[ℝ] ℝ=>A w) heq
  simpa [L] using hv

theorem top_not_fixed : stripModel (1/4,1)≠baseline (1/4,1) := by
  intro h
  have hc := congrFun h 1
  norm_num [stripModel,baseline,quarter_sin_cos.1] at hc

/-- Vertical edge VALUE matching does not give derivative or germ matching. -/
theorem vertical_derivative_mismatch (v : ℝ) (hv : v≠0) :
    fderiv ℝ stripModel (0,v) (1,0)≠fderiv ℝ baseline (0,v) (1,0) := by
  intro h
  have hh := congrFun h 1
  rw [(vertical_u_derivative v).1,baseline_second_derivative] at hh
  exact (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hv) hh

theorem stripRawTarget_holds : stripRawTarget :=
  ⟨strip_smooth,strip_injective,strip_derivative_injective,strip_fderiv,closed_square_incidence,
    crossing_value,crossing_normal_derivative,crossing_normal_bijective,bottom_value,vertical_values,
    bottom_normal_derivative,bottom_normal_nonzero,vertical_u_derivative,baseline_second_derivative,top_not_fixed⟩

end Poincare4D.ActualBoundaryTwistStrip
