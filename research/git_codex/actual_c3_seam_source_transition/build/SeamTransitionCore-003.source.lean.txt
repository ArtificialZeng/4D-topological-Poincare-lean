import SeamTransitionTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3SeamSourceTransition
open Set Function Filter Topology
open scoped ContDiff
open ActualC3OutsideSeamSource
open FiniteKinkPorts (outerRadius)
open GlobalSelfPlumbing (normalRadius)

lemma inverse_source (m : ℕ) {x : ℝ × ℝ} (hx : x ∈ sourceBox) :
    inverseMap m (sourceMap m x) = x := by
  apply Prod.ext
  · change depth m ‖sourceMap m x‖ = x.1
    rw [sourceMap_norm m hx,depth_radius]
  · exact angle_sourceMap m hx

lemma source_inverse (m : ℕ) {z : ℂ} (hz : z.im < 0) : sourceMap m (inverseMap m z) = z := by
  change radius m (depth m ‖z‖) • ThreeStageSmoothAtlas.eArg (angle z) = z
  rw [radius_depth]
  exact polar_inverse hz

lemma inverse_mem (m : ℕ) {z : ℂ}
    (h0 : outerRadius m-1/64 < ‖z‖) (h1 : ‖z‖ < (9/8)*outerRadius m) (hz : z.im < 0) :
    inverseMap m z ∈ sourceBox := ⟨depth_bounds m ⟨h0,h1⟩,angle_bounds hz⟩

lemma radius_contDiffAt (m : ℕ) {d : ℝ} (hd : d ≠ 0) : ContDiffAt ℝ ∞ (radius m) d := by
  rcases lt_or_gt_of_ne hd with hn|hp
  · have he : radius m =ᶠ[𝓝 d] (fun u => (1-u/normalRadius)*outerRadius m) := by
      filter_upwards [Iio_mem_nhds hn] with u hu
      change u < 0 at hu
      simp only [radius,ite_eq_right (not_le.mpr hu)]
    exact ((contDiffAt_const.sub (contDiffAt_id.div_const _)).mul contDiffAt_const).congr_of_eventuallyEq he
  · have he : radius m =ᶠ[𝓝 d] (fun u => outerRadius m-u) := by
      filter_upwards [Ioi_mem_nhds hp] with u hu
      change 0 < u at hu
      simp only [radius,ite_eq_left hu.le]
    exact (contDiffAt_const.sub contDiffAt_id).congr_of_eventuallyEq he

lemma depth_contDiffAt (m : ℕ) {r : ℝ} (hr : r ≠ outerRadius m) : ContDiffAt ℝ ∞ (depth m) r := by
  rcases lt_or_gt_of_ne hr with hn|hp
  · have he : depth m =ᶠ[𝓝 r] (fun u => outerRadius m-u) := by
      filter_upwards [Iio_mem_nhds hn] with u hu
      change u < outerRadius m at hu
      simp only [depth,ite_eq_left hu.le]
    exact (contDiffAt_const.sub contDiffAt_id).congr_of_eventuallyEq he
  · have he : depth m =ᶠ[𝓝 r] (fun u => normalRadius*(1-u/outerRadius m)) := by
      filter_upwards [Ioi_mem_nhds hp] with u hu
      change outerRadius m < u at hu
      simp only [depth,ite_eq_right (not_le.mpr hu)]
    exact (contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_id.div_const _))).congr_of_eventuallyEq he

lemma source_contDiffAt (m : ℕ) {x : ℝ × ℝ} (hx0 : x.1 ≠ 0) : ContDiffAt ℝ ∞ (sourceMap m) x :=
  ((radius_contDiffAt m hx0).comp x contDiffAt_fst).smul
    (ThreeStageSmoothAtlas.contDiff_eArg.contDiffAt.comp x contDiffAt_snd)

lemma angle_contDiffAt {z : ℂ} (hz : z.im < 0) : ContDiffAt ℝ ∞ angle z := by
  have hl : ContDiffAt ℝ ∞ Complex.log z :=
    (Complex.contDiffAt_log (Or.inr (ne_of_lt hz))).restrict_scalars ℝ
  have ha : ContDiffAt ℝ ∞ Complex.arg z := by
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using Complex.imCLM.contDiff.contDiffAt.comp z hl
  exact contDiffAt_const.add (ha.div_const _)

lemma source_norm_ne_radius (m : ℕ) {x : ℝ × ℝ} (hx : x ∈ sourceBox) (hx0 : x.1 ≠ 0) :
    ‖sourceMap m x‖ ≠ outerRadius m := by
  intro he
  have h := depth_radius m x.1
  rw [← sourceMap_norm m hx,he] at h
  have hd : depth m (outerRadius m) = 0 := by simp [depth]
  rw [hd] at h
  exact hx0 h.symm

lemma inverse_contDiffAt (m : ℕ) {x : ℝ × ℝ} (hx : x ∈ sourceBox) (hx0 : x.1 ≠ 0) :
    ContDiffAt ℝ ∞ (inverseMap m) (sourceMap m x) := by
  have hn : sourceMap m x ≠ 0 := by
    apply norm_pos_iff.mp
    rw [sourceMap_norm m hx]
    exact radius_pos m hx.1
  exact ((depth_contDiffAt m (source_norm_ne_radius m hx hx0)).comp _ (contDiffAt_norm ℝ hn)).prodMk
    (angle_contDiffAt (sourceMap_im_neg m hx))

lemma source_derivative_injective (m : ℕ) {x : ℝ × ℝ} (hx : x ∈ sourceBox) (hx0 : x.1 ≠ 0) :
    Injective (fderiv ℝ (sourceMap m) x) := by
  have hf := (source_contDiffAt m hx0).differentiableAt (by simp)
  have hg := (inverse_contDiffAt m hx hx0).differentiableAt (by simp)
  have he : (inverseMap m ∘ sourceMap m) =ᶠ[𝓝 x] id := by
    filter_upwards [ActualC3OutsideSeamHomeomorph.sourceBox_open.mem_nhds hx] with y hy
    exact inverse_source m hy
  have hL : (fderiv ℝ (inverseMap m) (sourceMap m x)).comp (fderiv ℝ (sourceMap m) x) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [← fderiv_comp x hg hf,he.fderiv_eq,fderiv_id]
  intro a b hab
  have h := congrArg (fderiv ℝ (inverseMap m) (sourceMap m x)) hab
  have ha := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L a) hL
  have hb := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L b) hL
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at ha hb
  rw [←ha,←hb,h]

lemma inverse_derivative_injective (m : ℕ) {x : ℝ × ℝ} (hx : x ∈ sourceBox) (hx0 : x.1 ≠ 0) :
    Injective (fderiv ℝ (inverseMap m) (sourceMap m x)) := by
  have hf := (source_contDiffAt m hx0).differentiableAt (by simp)
  have hg := (inverse_contDiffAt m hx hx0).differentiableAt (by simp)
  have hf' : DifferentiableAt ℝ (sourceMap m) (inverseMap m (sourceMap m x)) := by
    rw [inverse_source m hx]
    exact hf
  have he : (sourceMap m ∘ inverseMap m) =ᶠ[𝓝 (sourceMap m x)] id := by
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds
      (sourceMap_im_neg m hx)] with z hz
    exact source_inverse m hz
  have hL : (fderiv ℝ (sourceMap m) (inverseMap m (sourceMap m x))).comp
      (fderiv ℝ (inverseMap m) (sourceMap m x)) = ContinuousLinearMap.id ℝ ℂ := by
    rw [← fderiv_comp _ hf' hg,he.fderiv_eq,fderiv_id]
  intro a b hab
  have h := congrArg (fderiv ℝ (sourceMap m) (inverseMap m (sourceMap m x))) hab
  have ha := congrArg (fun L : ℂ →L[ℝ] ℂ => L a) hL
  have hb := congrArg (fun L : ℂ →L[ℝ] ℂ => L b) hL
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at ha hb
  rw [←ha,←hb,h]

end Poincare4D.ActualC3SeamSourceTransition
