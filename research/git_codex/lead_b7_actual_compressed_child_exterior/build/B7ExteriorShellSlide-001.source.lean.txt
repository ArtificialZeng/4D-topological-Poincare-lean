import B7ExteriorClampCoordinates

/-! Moving the actual shell to positive depth while retaining phase and normalized radius. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7Exterior
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open SmoothStageLead SeamCompression B7BBranch

/-- The fraction of the available radial shell width measured from the inner disk. -/
def normalizedRadius (δ h lam : ℝ) (q : ℂ × ℂ) : ℝ :=
  (‖q.2‖ - inner δ h lam q) / (δ - inner δ h lam q)

def slideDepth (h : ℝ) (p : unitInterval × (ℂ × ℂ)) : ℝ :=
  (1 - (p.1 : ℝ)) * p.2.1.im + (p.1 : ℝ) * (h / 2)

def shellRadius (δ h lam t τ : ℝ) : ℝ :=
  scale h lam t * δ + τ * (δ - scale h lam t * δ)

def slideCoord (δ h lam : ℝ) (p : unitInterval × (ℂ × ℂ)) : ℂ × ℂ :=
  (⟨p.2.1.re, slideDepth h p⟩,
    (shellRadius δ h lam (slideDepth h p) (normalizedRadius δ h lam p.2) / ‖p.2.2‖) • p.2.2)

variable {δ h lam : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hp : 0 < lam) (hl : lam < 1)

include hh in
theorem slideDepth_nonneg {q : ℂ × ℂ} (hq : 0 ≤ q.1.im) (u : unitInterval) : 0 ≤ slideDepth h (u,q) :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) hq) (mul_nonneg u.2.1 (by positivity))

include hh in
theorem slideDepth_lt {q : ℂ × ℂ} (hq : q.1.im < h) (u : unitInterval) : slideDepth h (u,q) < h := by
  have hm : h / 2 < h := by linarith
  by_cases hu : (u : ℝ) = 0
  · simpa [slideDepth,hu] using hq
  · have h₀ := mul_nonneg (sub_nonneg.mpr u.2.2) (sub_nonneg.mpr hq.le)
    have h₁ := mul_pos (lt_of_le_of_ne u.2.1 (Ne.symm hu)) (sub_pos.mpr hm)
    change (1 - (u : ℝ)) * q.1.im + (u : ℝ) * (h/2) < h
    nlinarith only [h₀,h₁]

include hh in
theorem slideDepth_pos {q : ℂ × ℂ} (hq : 0 < q.1.im) (u : unitInterval) : 0 < slideDepth h (u,q) := by
  by_cases hu : (u : ℝ) = 0
  · simpa [slideDepth,hu] using hq
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr u.2.2) hq.le)
      (mul_pos (lt_of_le_of_ne u.2.1 (Ne.symm hu)) (by positivity))

include hδ hh hl in
theorem width_pos {t : ℝ} (ht : t < h) : 0 < δ - scale h lam t * δ :=
  sub_pos.mpr (mul_lt_of_lt_one_left hδ (scale_lt_one hh hl ht))

include hδ hh hl in
theorem normalizedRadius_bounds {q : ℂ × ℂ} (hq : q ∈ shellCoords δ h lam) :
    0 < normalizedRadius δ h lam q ∧ normalizedRadius δ h lam q ≤ 1 := by
  have hw := width_pos hδ hh hl hq.2.1
  refine ⟨div_pos (sub_pos.mpr hq.2.2.1) hw, (div_le_iff₀ hw).2 ?_⟩
  simpa only [one_mul, inner] using sub_le_sub_right hq.2.2.2 (inner δ h lam q)

include hδ hh hl in
theorem shellRadius_bounds {t τ : ℝ} (ht : t < h) (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    scale h lam t * δ < shellRadius δ h lam t τ ∧ shellRadius δ h lam t τ ≤ δ := by
  have hw := width_pos hδ hh hl ht
  have h₀ := mul_pos hτ hw
  have h₁ := mul_le_mul_of_nonneg_right hτ' hw.le
  change _ < scale h lam t * δ + τ * (δ - scale h lam t * δ) ∧ _
  constructor
  · linarith only [h₀]
  · change scale h lam t * δ + τ * (δ - scale h lam t * δ) ≤ δ
    linarith only [h₁]

include hδ hh hp hl

private theorem shell_normal_pos {q : ℂ × ℂ} (hq : q ∈ shellCoords δ h lam) : 0 < ‖q.2‖ :=
  (inner_pos hδ hh hp hl (shellCoords_subset_strip δ h lam hq)).trans hq.2.2.1

theorem slide_norm {q : ℂ × ℂ} (hq : q ∈ shellCoords δ h lam) (u : unitInterval) :
    ‖(slideCoord δ h lam (u,q)).2‖ = shellRadius δ h lam (slideDepth h (u,q)) (normalizedRadius δ h lam q) := by
  have hn := shell_normal_pos hδ hh hp hl hq
  have ht := slideDepth_lt hh hq.2.1 u
  have hτ := normalizedRadius_bounds hδ hh hl hq
  let t := slideDepth h (u,q)
  let r := shellRadius δ h lam t (normalizedRadius δ h lam q)
  have hb : 0 < scale h lam t * δ :=
    mul_pos (scale_bounds hh hp hl (slideDepth_nonneg hh hq.1 u) ht.le).1 hδ
  have hr : 0 < r := hb.trans (shellRadius_bounds hδ hh hl ht hτ.1 hτ.2).1
  change ‖(r / ‖q.2‖) • q.2‖ = r
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr hn),div_mul_cancel₀ _ hn.ne']

theorem slide_in_shell {q : ℂ × ℂ} (hq : q ∈ shellCoords δ h lam) (u : unitInterval) :
    slideCoord δ h lam (u,q) ∈ shellCoords δ h lam := by
  have ht := slideDepth_lt hh hq.2.1 u
  have hτ := normalizedRadius_bounds hδ hh hl hq
  have hr := shellRadius_bounds hδ hh hl ht hτ.1 hτ.2
  refine ⟨slideDepth_nonneg hh hq.1 u,ht,?_⟩
  change scale h lam (slideDepth h (u,q)) * δ < ‖(slideCoord δ h lam (u,q)).2‖ ∧
    ‖(slideCoord δ h lam (u,q)).2‖ ≤ δ
  rwa [slide_norm hδ hh hp hl hq]

theorem slide_preserves_normalizedRadius {q : ℂ × ℂ} (hq : q ∈ shellCoords δ h lam) (u : unitInterval) :
    normalizedRadius δ h lam (slideCoord δ h lam (u,q)) = normalizedRadius δ h lam q := by
  let t := slideDepth h (u,q)
  let τ := normalizedRadius δ h lam q
  change (‖(slideCoord δ h lam (u,q)).2‖ - scale h lam t * δ) / (δ - scale h lam t * δ) = τ
  rw [slide_norm hδ hh hp hl hq]
  change (shellRadius δ h lam t τ - scale h lam t * δ) / (δ - scale h lam t * δ) = τ
  rw [shellRadius,add_sub_cancel_left,mul_div_cancel_right₀ _ (width_pos hδ hh hl (slideDepth_lt hh hq.2.1 u)).ne']

theorem slide_zero {q : ℂ × ℂ} (hq : q ∈ shellCoords δ h lam) : slideCoord δ h lam (0,q) = q := by
  have ht : slideDepth h (0,q) = q.1.im := by simp [slideDepth]
  have hr : shellRadius δ h lam q.1.im (normalizedRadius δ h lam q) = ‖q.2‖ := by
    unfold normalizedRadius shellRadius inner
    rw [div_mul_cancel₀ _ (width_pos hδ hh hl hq.2.1).ne']
    ring
  refine Prod.ext ?_ ?_
  · exact Complex.ext rfl ht
  · change (shellRadius δ h lam (slideDepth h (0,q)) (normalizedRadius δ h lam q) / ‖q.2‖) • q.2 = q.2
    rw [ht,hr,div_self (shell_normal_pos hδ hh hp hl hq).ne',one_smul]

theorem continuousOn_slideCoord : ContinuousOn (slideCoord δ h lam) (univ ×ˢ shellCoords δ h lam) := by
  let P := unitInterval × (ℂ × ℂ)
  let D : Set P := univ ×ˢ shellCoords δ h lam
  let z := fun p : P => p.2.2
  let a := fun p : P => p.2.1.im
  let u := fun p : P => (p.1 : ℝ)
  have hz : Continuous z := continuous_snd.comp continuous_snd
  have ha : Continuous a := Complex.continuous_im.comp (continuous_fst.comp continuous_snd)
  have hu : Continuous u := continuous_subtype_val.comp continuous_fst
  have ht : Continuous (slideDepth h) := ((continuous_const.sub hu).mul ha).add (hu.mul_const _)
  have hb₀ : Continuous (fun p : P => inner δ h lam p.2) := ((continuous_scale h lam).comp ha).mul_const _
  have hb₁ : Continuous (fun p : P => scale h lam (slideDepth h p) * δ) := ((continuous_scale h lam).comp ht).mul_const _
  have hτ : ContinuousOn (fun p : P => normalizedRadius δ h lam p.2) D :=
    (hz.norm.sub hb₀).continuousOn.div (continuous_const.sub hb₀).continuousOn
      (fun p hp' => (width_pos hδ hh hl hp'.2.2.1).ne')
  have hr : ContinuousOn (fun p : P => shellRadius δ h lam (slideDepth h p) (normalizedRadius δ h lam p.2)) D :=
    hb₁.continuousOn.add (hτ.mul (continuous_const.sub hb₁).continuousOn)
  have hphase : Continuous (fun p : P => (slideCoord δ h lam p).1) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_re.comp (continuous_fst.comp continuous_snd)).prodMk ht)
  exact hphase.continuousOn.prodMk ((hr.div hz.norm.continuousOn
    (fun p hp' => (shell_normal_pos hδ hh hp hl hp'.2).ne')).smul hz.continuousOn)

end Poincare4D.B7Exterior
