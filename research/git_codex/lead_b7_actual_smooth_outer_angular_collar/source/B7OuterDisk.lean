import B7OuterProfile

noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology
open scoped ContDiff
namespace Poincare4D.B7OuterCollar

open B7Parent (NormalDisk)
open B7AngularRepair (linearTime hinge hinge_right)

structure Width {δ R : ℝ} (inner : B7AngularRepair.Width δ R) where
  value : ℝ
  pos : 0 < value
  separate : δ + inner.value < R - value

def factor (δ R ε e lam t r : ℝ) : ℝ :=
  B7AngularRepair.factor δ R ε (linearTime lam t) r +
    defect δ R lam t * ((R-r) - hinge e (R-r)) / max δ r

def normal (δ R ε e lam : ℝ) (p : ℝ × ℂ) : ℂ :=
  factor δ R ε e lam p.1 ‖p.2‖ • p.2

theorem normal_agrees {δ R ε e lam t : ℝ} {z : ℂ} (he : 0 < e) (hz : ‖z‖ ≤ R-e) :
    normal δ R ε e lam (t,z) = B7AngularRepair.normal δ R ε lam (t,z) := by
  simp [normal,factor,B7AngularRepair.normal,hinge_right he (by linarith : e ≤ R-‖z‖)]

theorem factor_mul {δ R ε e lam t r : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (he : 0 < e)
    (hsep : δ + ε < R-e) :
    factor δ R ε e lam t r * r = radius δ R ε e lam (t,r) := by
  by_cases hr : r ≤ δ
  · have h : e ≤ R-r := by linarith
    simp [factor,radius,hinge_right he h,B7AngularRepair.factor_mul hδ hε]
  · rw [factor,add_mul,B7AngularRepair.factor_mul hδ hε,max_eq_right (le_of_not_ge hr),
      div_mul_cancel₀ _ (hδ.trans (lt_of_not_ge hr)).ne']
    rfl

theorem factor_pos {δ R ε e lam t r : ℝ} (hδ : 0 < δ) (hR : δ < R)
    (hε : 0 < ε) (hl : 0 < lam) (hl' : lam ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hr : r ≤ R) : 0 < factor δ R ε e lam t r := by
  have hL := B7AngularRepair.time_bounds hl hl' ht
  have hx : 0 ≤ R-r := sub_nonneg.mpr hr
  have hh : hinge e (R-r) ≤ R-r := by
    unfold hinge
    exact mul_le_of_le_one_right hx (Real.smoothTransition.le_one _)
  exact add_pos_of_pos_of_nonneg (B7AngularRepair.factor_pos hδ hR hε hL.1 hL.2 _)
    (div_nonneg (mul_nonneg (defect_nonneg hδ hR hl hl' ht) (sub_nonneg.mpr hh))
      (hδ.le.trans (le_max_left _ _)))

theorem norm_normal {δ R ε e lam t : ℝ} (hδ : 0 < δ) (hR : δ < R)
    (hε : 0 < ε) (he : 0 < e) (hsep : δ + ε < R-e) (hl : 0 < lam) (hl' : lam ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖normal δ R ε e lam (t,z)‖ = radius δ R ε e lam (t,‖z‖) := by
  rw [normal,norm_smul,Real.norm_eq_abs,abs_of_pos (factor_pos hδ hR hε hl hl' ht hz),
    factor_mul hδ hε he hsep]

theorem normal_identity {δ R ε e lam t : ℝ} (hδ : 0 < δ) (hR : δ < R) (hε : 0 < ε)
    (he : 0 < e) (hsep : δ + ε < R-e) {z : ℂ} (hz : R-e/2 ≤ ‖z‖) :
    normal δ R ε e lam (t,z) = z := by
  have h : ‖z‖ ≠ 0 := by linarith
  have hf := factor_mul (R := R) (lam := lam) (t := t) (r := ‖z‖) hδ hε he hsep
  rw [radius_identity hR hε he hsep.le hz] at hf
  rw [normal,show factor δ R ε e lam t ‖z‖ = 1 from
    mul_right_cancel₀ h (by simpa only [one_mul] using hf),one_smul]

theorem normal_zero_time (δ R ε e lam : ℝ) (z : ℂ) : normal δ R ε e lam (0,z) = z := by
  simp [normal,factor,B7AngularRepair.factor,defect,linearTime,B7AngularRepair.coefficient]

theorem normal_smooth {δ R ε e : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (he : 0 < e)
    (hsep : δ + ε < R-e) (lam : ℝ) : ContDiff ℝ ∞ (normal δ R ε e lam) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : ‖p.2‖ < R-e
  · apply (B7AngularRepair.normal_smooth hδ hε R lam).contDiffAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hp] with q hq
    exact normal_agrees he hq.le
  · have hn : 0 < ‖p.2‖ := by linarith [le_of_not_gt hp]
    have hs : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ‖q.2‖) p :=
      ContDiffAt.norm ℝ contDiffAt_snd (norm_pos_iff.mp hn)
    have hf : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ =>
        (radius δ R ε e lam (q.1,‖q.2‖) / ‖q.2‖) • q.2) p :=
      (((radius_smooth δ R ε e lam).contDiffAt.comp p (contDiffAt_fst.prodMk hs)).div
        hs hn.ne').smul contDiffAt_snd
    apply hf.congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt continuous_snd.norm.continuousAt hn] with q hq
    unfold normal
    rw [← factor_mul (R := R) (lam := lam) (t := q.1) hδ hε he hsep,mul_div_cancel_right₀ _ hq.ne']

section Disk
variable {δ R lam : ℝ} (hδ : 0 < δ) (hR : δ < R) (I : B7AngularRepair.Width δ R)
  (W : Width I) (hlam : 0 < lam) (hle : lam ≤ 1)

def disk (u : unitInterval) (z : NormalDisk R) : NormalDisk R :=
  ⟨normal δ R I.value W.value lam (u.val,z.val),mem_closedBall_zero_iff.mpr (by
    rw [norm_normal hδ hR I.pos W.pos W.separate hlam hle u.property
      (mem_closedBall_zero_iff.mp z.property)]
    apply ((radius_strictMono hδ hR I.pos W.pos W.separate hlam hle u.property).monotone
      (mem_closedBall_zero_iff.mp z.property)).trans_eq
    exact radius_identity hR I.pos W.pos W.separate.le (by linarith [W.pos]))⟩

theorem disk_continuous :
    Continuous (fun p : unitInterval × NormalDisk R => disk hδ hR I W hlam hle p.1 p.2) :=
  ((normal_smooth hδ I.pos W.pos W.separate lam).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem disk_identity (u : unitInterval) (z : NormalDisk R) (hz : R-W.value/2 ≤ ‖z.val‖) :
    disk hδ hR I W hlam hle u z = z :=
  Subtype.ext (normal_identity hδ hR I.pos W.pos W.separate hz)

theorem disk_bijective (u : unitInterval) : Function.Bijective (disk hδ hR I W hlam hle u) := by
  have hn {z : NormalDisk R} := norm_normal hδ hR I.pos W.pos W.separate hlam hle u.property
    (mem_closedBall_zero_iff.mp z.property)
  have hm := radius_strictMono hδ hR I.pos W.pos W.separate hlam hle u.property
  constructor
  · intro z w he
    have hv : normal δ R I.value W.value lam (u.val,z.val) =
        normal δ R I.value W.value lam (u.val,w.val) := congrArg Subtype.val he
    have hr := congrArg norm hv
    rw [hn (z := z),hn (z := w)] at hr
    have hz := hm.injective hr
    apply Subtype.ext
    change factor δ R I.value W.value lam u.val ‖z.val‖ • z.val =
      factor δ R I.value W.value lam u.val ‖w.val‖ • w.val at hv
    rw [hz] at hv
    exact smul_right_injective ℂ
      (factor_pos hδ hR I.pos hlam hle u.property (mem_closedBall_zero_iff.mp w.property)).ne' hv
  · intro w
    let f := fun r => radius δ R I.value W.value lam (u.val,r)
    have hc : Continuous f := (radius_smooth δ R I.value W.value lam).continuous.comp
      (continuous_const.prodMk continuous_id)
    have hzero : f 0 = 0 := by
      rw [show f 0 = radius δ R I.value W.value lam (u.val,0) from rfl,
        radius_agrees W.pos (by linarith [W.separate,hδ,I.pos] : 0 ≤ R-W.value),
        B7AngularRepair.radius_left I.pos hδ.le,mul_zero]
    have houter : f R = R := radius_identity hR I.pos W.pos W.separate.le (by linarith [W.pos])
    obtain ⟨r,hr,hf⟩ := intermediate_value_Icc (hδ.trans hR).le hc.continuousOn
      (show ‖w.val‖ ∈ Icc (f 0) (f R) by
        rw [hzero,houter]
        exact ⟨norm_nonneg _,mem_closedBall_zero_iff.mp w.property⟩)
    let g := factor δ R I.value W.value lam u.val r
    have hg : 0 < g := factor_pos hδ hR I.pos hlam hle u.property hr.2
    let z := g⁻¹ • w.val
    have hz : ‖z‖ = r := by
      change ‖g⁻¹ • w.val‖ = r
      have hp : g*r = f r := factor_mul hδ I.pos W.pos W.separate
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hg),← hf,← hp,
        ← mul_assoc,inv_mul_cancel₀ hg.ne',one_mul]
    refine ⟨⟨z,mem_closedBall_zero_iff.mpr (hz ▸ hr.2)⟩,Subtype.ext ?_⟩
    change factor δ R I.value W.value lam u.val ‖z‖ • z = w.val
    rw [hz]
    change g • (g⁻¹ • w.val) = w.val
    rw [smul_smul,mul_inv_cancel₀ hg.ne',one_smul]

end Disk

end Poincare4D.B7OuterCollar
