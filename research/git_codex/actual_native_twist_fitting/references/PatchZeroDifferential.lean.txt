import PatchNormalZero
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ClosedBoundaryTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip

def localSection (q : Plane) : Plane :=
  (-Real.cos (angle q.1)/Real.sin (angle q.1),
    1/2-2*q.2*(1-Real.cos (angle q.1))/Real.sin (angle q.1))

theorem local_section_eq {τ : ℝ} (ht : flatTime τ=1/4) : sectionReading =ᶠ[𝓝 (τ,(1/4:ℝ))] localSection := by
  have he : ∀ᶠ q : Plane in 𝓝 (τ,(1/4:ℝ)), q.2<1/2 :=
    (continuous_snd.tendsto (τ,(1/4:ℝ))).eventually (eventually_lt_nhds (by norm_num : (1/4:ℝ)<1/2))
  have hn : ∀ᶠ q : Plane in 𝓝 (τ,(1/4:ℝ)), Real.sin (angle q.1)≠0 :=
    (show Continuous (fun q : Plane=>Real.sin (angle q.1)) by fun_prop).continuousAt.eventually_ne
      (by rw [(crossing_trig ht).1]; norm_num)
  filter_upwards [he,hn] with q hq hne
  unfold sectionReading localSection
  rw [a_formula,b_formula,d_formula,amplitude_low hq.le,amplitude_deriv_low hq]
  apply Prod.ext
  · simp
  · dsimp
    field_simp [hne]
    ring

def zeroDerivative (τ : ℝ) : Plane →L[ℝ] Plane :=
  ((2*Real.pi*deriv flatTime τ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((-Real.pi*deriv flatTime τ) • ContinuousLinearMap.fst ℝ ℝ ℝ-
      (2:ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem local_hasFDerivAt {τ : ℝ} (ht : flatTime τ=1/4) :
    HasFDerivAt localSection (zeroDerivative τ) (τ,1/4) := by
  let q : Plane := (τ,1/4)
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hu : HasFDerivAt (fun z : Plane=>z.1) A q := hasFDerivAt_fst
  have hv : HasFDerivAt (fun z : Plane=>z.2) B q := hasFDerivAt_snd
  have hh := (flatTime_smooth.differentiable (by norm_num) τ).hasDerivAt.comp_hasFDerivAt q hu
  have htheta := hh.const_mul (2*Real.pi)
  have hs := htheta.sin
  have hc := htheta.cos
  have hv0 := crossing_trig ht
  have hav : 2*Real.pi*flatTime τ=Real.pi/2 := by rw [ht]; ring
  have hsne : Real.sin (2*Real.pi*flatTime q.1)≠0 := by simpa only [q,angle] using (show Real.sin (angle τ)≠0 by rw [hv0.1];norm_num)
  have hinv := (hasDerivAt_inv hsne).comp_hasFDerivAt q hs
  have hfirst := hc.neg.smul hinv
  have hsecond := (((hv.const_mul 2).smul (hc.const_sub 1)).smul hinv).const_sub (1/2)
  convert hfirst.prodMk hsecond using 1
  all_goals ext
  all_goals simp [localSection,zeroDerivative,angle,q,A,B,hav,smul_eq_mul]
  all_goals ring

theorem section_zero {τ : ℝ} (ht : flatTime τ=1/4) : sectionReading (τ,1/4)=0 := by
  have hs := crossing_trig ht
  unfold sectionReading
  rw [a_formula,b_formula,d_formula]
  dsimp
  rw [amplitude_low (by norm_num : (1/4:ℝ)≤1/2),amplitude_deriv_low (by norm_num : (1/4:ℝ)<1/2),hs.1,hs.2]
  norm_num

theorem section_derivative {τ : ℝ} (ht : flatTime τ=1/4) (A B : ℝ) :
    fderiv ℝ sectionReading (τ,1/4) (A,B)=
      (2*Real.pi*deriv flatTime τ*A,-Real.pi*deriv flatTime τ*A-2*B) := by
  have h := (local_hasFDerivAt ht).congr_of_eventuallyEq (local_section_eq ht)
  rw [h.fderiv]
  simp [zeroDerivative]

theorem section_derivative_bijective {τ : ℝ} (ht : flatTime τ=1/4) (hp : 0<deriv flatTime τ) :
    Bijective (fderiv ℝ sectionReading (τ,1/4)) := by
  have hn : Real.pi*deriv flatTime τ≠0 := ne_of_gt (mul_pos Real.pi_pos hp)
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ he
    rw [section_derivative ht,section_derivative ht] at he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp at h1 h2
    have ha : a=c := by apply mul_left_cancel₀ hn; nlinarith
    apply Prod.ext ha
    nlinarith
  · rintro ⟨a,b⟩
    refine ⟨(a/(2*Real.pi*deriv flatTime τ),-b/2-a/4),?_⟩
    rw [section_derivative ht]
    apply Prod.ext
    all_goals dsimp
    all_goals field_simp
    all_goals ring

theorem orientation_at_zero {τ : ℝ} (ht : flatTime τ=1/4) : Matrix.det (orientedMatrix (τ,1/4))=1 := by
  have hs := crossing_trig ht
  unfold orientedMatrix
  rw [Matrix.det_transpose]
  simp only [uColumn,vColumn,patch_fderiv]
  dsimp
  rw [amplitude_low (by norm_num : (1/4:ℝ)≤1/2),amplitude_deriv_low (by norm_num : (1/4:ℝ)<1/2),hs.1,hs.2]
  norm_num [e2,e3,Matrix.det_succ_row_zero,Fin.sum_univ_succ]
end Poincare4D.ClosedBoundaryTwistPatch
