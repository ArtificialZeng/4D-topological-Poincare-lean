import B7BendProfile

noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology
open scoped ContDiff
namespace Poincare4D.B7AngularRepair

open B7Parent (NormalDisk)
open DifferentialGeometry.Topology

def factor (δ R ε L : ℝ) (r : ℝ) : ℝ :=
  L + coefficient δ R L * hinge ε (r - δ) / max δ r

def normal (δ R ε lam : ℝ) (p : ℝ × ℂ) : ℂ :=
  factor δ R ε (linearTime lam p.1) ‖p.2‖ • p.2

theorem normal_left {δ R ε lam t : ℝ} {z : ℂ} (hε : 0 < ε) (hz : ‖z‖ ≤ δ) :
    normal δ R ε lam (t,z) = linearTime lam t • z := by
  simp [normal,factor,hinge_left hε (sub_nonpos.mpr hz)]

theorem normal_left_margin {δ R ε lam t : ℝ} {z : ℂ}
    (hε : 0 < ε) (hz : ‖z‖ ≤ δ + ε/2) :
    normal δ R ε lam (t,z) = linearTime lam t • z := by
  simp [normal,factor,hinge_left_margin hε (by linarith : ‖z‖ - δ ≤ ε/2)]

theorem normal_right {δ R ε lam t : ℝ} {z : ℂ} (hε : 0 < ε) (hz : δ + ε ≤ ‖z‖) :
    normal δ R ε lam (t,z) = B7Parent.radialNormal δ R (linearTime lam t) z := by
  unfold normal factor B7Parent.radialNormal
  change (linearTime lam t + coefficient δ R (linearTime lam t) * hinge ε (‖z‖ - δ) /
      max δ ‖z‖) • z =
    (linearTime lam t + coefficient δ R (linearTime lam t) * max 0 (‖z‖ - δ) /
      max δ ‖z‖) • z
  rw [hinge_right hε (by linarith : ε ≤ ‖z‖ - δ),max_eq_right (by linarith : 0 ≤ ‖z‖ - δ)]

theorem factor_pos {δ R ε L : ℝ} (hδ : 0 < δ) (hR : δ < R) (hε : 0 < ε)
    (hL : 0 < L) (hle : L ≤ 1) (r : ℝ) : 0 < factor δ R ε L r :=
  add_pos_of_pos_of_nonneg hL
    (div_nonneg (mul_nonneg (coefficient_nonneg hδ hR hle) (hinge_nonneg hε _))
      (hδ.le.trans (le_max_left _ _)))

theorem factor_mul {δ R ε lam t r : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    factor δ R ε (linearTime lam t) r * r = radius δ R ε lam (t,r) := by
  by_cases hr : r ≤ δ
  · simp [factor,radius,hinge_left hε (sub_nonpos.mpr hr)]
  · have h : δ < r := lt_of_not_ge hr
    rw [factor,radius,max_eq_right h.le,add_mul,div_mul_cancel₀ _ (hδ.trans h).ne']

theorem norm_normal {δ R ε lam t : ℝ} (hδ : 0 < δ) (hR : δ < R) (hε : 0 < ε)
    (hlam : 0 < lam) (hle : lam ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℂ) :
    ‖normal δ R ε lam (t,z)‖ = radius δ R ε lam (t,‖z‖) := by
  have h := time_bounds hlam hle ht
  rw [normal,norm_smul,Real.norm_eq_abs,
    abs_of_pos (factor_pos hδ hR hε h.1 h.2 _),factor_mul hδ hε]

theorem normal_zero_time (δ R ε lam : ℝ) (z : ℂ) : normal δ R ε lam (0,z) = z := by
  simp [normal,factor,linearTime,coefficient]

/-- The original complex normal direction is kept. At zero the inner
linear formula proves joint smoothness without differentiating the norm. -/
theorem normal_smooth {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (R lam : ℝ) :
    ContDiff ℝ ∞ (normal δ R ε lam) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hL : ContDiff ℝ ∞ (fun q : ℝ × ℂ => linearTime lam q.1) :=
    (contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)
  by_cases hp : ‖p.2‖ < δ
  · apply (hL.smul contDiff_snd).contDiffAt.congr_of_eventuallyEq
    filter_upwards [(continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hp)] with q hq
    exact normal_left hε hq.le
  · have hn : 0 < ‖p.2‖ := hδ.trans_le (le_of_not_gt hp)
    have hs : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ‖q.2‖) p :=
      ContDiffAt.norm ℝ contDiffAt_snd (norm_pos_iff.mp hn)
    have he : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ =>
        (radius δ R ε lam (q.1,‖q.2‖) / ‖q.2‖) • q.2) p :=
      (((radius_smooth δ R ε lam).contDiffAt.comp p (contDiffAt_fst.prodMk hs)).div
        hs hn.ne').smul contDiffAt_snd
    apply he.congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt continuous_snd.norm.continuousAt hn] with q hq
    unfold normal
    rw [← factor_mul hδ hε (R := R) (lam := lam) (t := q.1),mul_div_cancel_right₀ _ hq.ne']

structure Width (δ R : ℝ) where
  value : ℝ
  pos : 0 < value
  fits : δ + value < R

section Disk

variable {δ R lam : ℝ} (hδ : 0 < δ) (hR : δ < R) (W : Width δ R)
  (hlam : 0 < lam) (hle : lam ≤ 1)

def disk (u : unitInterval) (z : NormalDisk R) : NormalDisk R :=
  ⟨normal δ R W.value lam (u.val,z.val),mem_closedBall_zero_iff.mpr (by
    rw [norm_normal hδ hR W.pos hlam hle u.property]
    apply ((radius_strictMono hδ hR W.pos hlam hle u.property).monotone
      (mem_closedBall_zero_iff.mp z.property)).trans_eq
    rw [radius_right W.pos W.fits.le,B7Parent.radialRadius_outer hR])⟩

theorem disk_continuous :
    Continuous (fun p : unitInterval × NormalDisk R => disk hδ hR W hlam hle p.1 p.2) :=
  ((normal_smooth hδ W.pos R lam).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem disk_outer (u : unitInterval) (z : NormalDisk R) (hz : ‖z.val‖ = R) :
    disk hδ hR W hlam hle u z = z := by
  apply Subtype.ext
  exact (normal_right W.pos (by rw [hz]; exact W.fits.le)).trans (B7Parent.radialNormal_outer hδ hR hz)

theorem disk_bijective (u : unitInterval) : Function.Bijective (disk hδ hR W hlam hle u) := by
  let L := linearTime lam u.val
  have hL := time_bounds hlam hle u.property
  have hn := norm_normal hδ hR W.pos hlam hle u.property
  have hmono := radius_strictMono hδ hR W.pos hlam hle u.property
  constructor
  · intro z w he
    have he' : normal δ R W.value lam (u.val,z.val) = normal δ R W.value lam (u.val,w.val) :=
      congrArg Subtype.val he
    have hm := congrArg norm he'
    rw [hn,hn] at hm
    have hz := hmono.injective hm
    apply Subtype.ext
    change factor δ R W.value L ‖z.val‖ • z.val = factor δ R W.value L ‖w.val‖ • w.val at he'
    rw [hz] at he'
    exact smul_right_injective ℂ (factor_pos hδ hR W.pos hL.1 hL.2 _).ne' he'
  · intro w
    have hc : Continuous (fun r => radius δ R W.value lam (u.val,r)) :=
      (radius_smooth δ R W.value lam).continuous.comp (continuous_const.prodMk continuous_id)
    have hw : ‖w.val‖ ∈ Icc (radius δ R W.value lam (u.val,0))
        (radius δ R W.value lam (u.val,R)) := by
      rw [radius_left W.pos hδ.le,mul_zero,radius_right W.pos W.fits.le,B7Parent.radialRadius_outer hR]
      exact ⟨norm_nonneg _,mem_closedBall_zero_iff.mp w.property⟩
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc (hδ.trans hR).le hc.continuousOn hw
    change radius δ R W.value lam (u.val,r) = ‖w.val‖ at he
    have hf := factor_pos hδ hR W.pos hL.1 hL.2 r
    let z : ℂ := (factor δ R W.value L r)⁻¹ • w.val
    have hz : ‖z‖ = r := by
      change ‖(factor δ R W.value L r)⁻¹ • w.val‖ = r
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hf),← he,
        ← factor_mul hδ W.pos,← mul_assoc,inv_mul_cancel₀ hf.ne',one_mul]
    refine ⟨⟨z,mem_closedBall_zero_iff.mpr (hz ▸ hr.2)⟩,Subtype.ext ?_⟩
    change factor δ R W.value L ‖z‖ • z = w.val
    rw [hz]
    change factor δ R W.value L r • ((factor δ R W.value L r)⁻¹ • w.val) = w.val
    rw [smul_smul,mul_inv_cancel₀ hf.ne',one_smul]

end Disk

end Poincare4D.B7AngularRepair
