import H3YModelSheets

/-! # H3YModelTower — Arcs, boundary loop `loopC`, tower collar, shadow, and zero-defect framing (MODEL)
Self-contained tower & framing geometry on `ModelFour` used ONLY for the T2 B-active MODEL
inhabitant (`bActiveModelPackageR5F`). -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.H3Y
open Poincare4D.CompactTriadInterface (Sphere2)
open Poincare4D.CoreCassonTarget (OpenAttachingRegion)
open Poincare4D.ThreadingContract (OpenCollar)

def dArc : C(unitInterval, Sphere2) :=
  ⟨fun t => mkSphere2 ((2 * t.val - 1) / 3) 0 (Real.sqrt (1 - ((2 * t.val - 1) / 3) ^ 2)) (by
      have h1 : -1 ≤ 2 * t.val - 1 := by linarith [t.property.1]
      have h2 : 2 * t.val - 1 ≤ 1 := by linarith [t.property.2]
      rw [Real.sq_sqrt (by nlinarith)]; ring),
   ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact ((continuous_const.mul continuous_subtype_val).sub continuous_const).div_const 3
      · exact continuous_const
      · exact Real.continuous_sqrt.comp (continuous_const.sub
          ((((continuous_const.mul continuous_subtype_val).sub continuous_const).div_const 3).pow 2)))).subtype_mk _⟩

def aArc : C(unitInterval, Sphere2) :=
  ⟨fun t => mkSphere2 (Real.cos (Real.pi * t.val)) (Real.sin (Real.pi * t.val)) 0
      (by linarith [Real.cos_sq_add_sin_sq (Real.pi * t.val)]),
   ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)
      · exact continuous_const)).subtype_mk _⟩

theorem dArc_isEmbedding : IsEmbedding dArc :=
  IsEmbedding.of_leftInverse
    (f := fun s : Sphere2 => clamp01 ((3 * s.val 0 + 1) / 2))
    (fun t => Subtype.ext (by
      change (clamp01 ((3 * ((2 * t.val - 1) / 3) + 1) / 2) : ℝ) = t.val
      have : (3 * ((2 * t.val - 1) / 3) + 1) / 2 = t.val := by ring
      rw [this]; exact clamp01_of_mem t.property.1 t.property.2))
    (continuous_clamp01.comp (((continuous_const.mul ((EuclideanSpace.proj 0).continuous.comp
      continuous_subtype_val)).add continuous_const).div_const 2))
    dArc.continuous

theorem aArc_isEmbedding : IsEmbedding aArc :=
  IsEmbedding.of_leftInverse
    (f := fun s : Sphere2 => clamp01 (Real.arccos (s.val 0) / Real.pi))
    (fun t => Subtype.ext (by
      change (clamp01 (Real.arccos (Real.cos (Real.pi * t.val)) / Real.pi) : ℝ) = t.val
      rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le t.property.1)
        (by nlinarith [Real.pi_pos, t.property.2]), mul_div_cancel_left₀ _ Real.pi_pos.ne']
      exact clamp01_of_mem t.property.1 t.property.2))
    (continuous_clamp01.comp ((Real.continuous_arccos.comp
      ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val)).div_const Real.pi))
    aArc.continuous

theorem dArc_endpoints : dArc 0 = dHit1 ∧ dArc 1 = dHit2 := by
  constructor <;> (apply Subtype.ext; ext k; fin_cases k <;> simp [dArc, dHit1, dHit2, mkSphere2, wHit] <;> norm_num)

theorem aArc_endpoints : aArc 0 = aHit2 ∧ aArc 1 = aHit1 := by
  constructor <;> (apply Subtype.ext; ext k; fin_cases k <;> simp [aArc, aHit1, aHit2, mkSphere2])

theorem dArc_clean {t : unitInterval} (h0 : 0 < t.val) (h1 : t.val < 1) (y : Sphere2) :
    dStd (dArc t) ≠ aStd y := by
  intro h; rcases (dStd_eq_aStd_iff _ _).mp h with ⟨hd, -⟩ | ⟨hd, -⟩
  · have := congrArg (fun s : Sphere2 => s.val 0) hd; change (2 * t.val - 1) / 3 = -1 / 3 at this; linarith
  · have := congrArg (fun s : Sphere2 => s.val 0) hd; change (2 * t.val - 1) / 3 = 1 / 3 at this; linarith

theorem aArc_clean {t : unitInterval} (h0 : 0 < t.val) (h1 : t.val < 1) (x : Sphere2) :
    aStd (aArc t) ≠ dStd x := by
  intro h; have h1' := congrFun h 1
  change rhoA 0 * Real.sin (Real.pi * t.val) = 0 at h1'
  have hs : 0 < Real.sin (Real.pi * t.val) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])
  have hr : rhoA 0 = 1 := by simp [rhoA]
  linarith [hr ▸ h1']

def loopCFun (t : unitInterval) : ℂ :=
  if t.val ≤ 1 / 2 then ⟨4 * t.val - 1, 0⟩
  else ⟨Real.cos (Real.pi * (2 * t.val - 1)), Real.sin (Real.pi * (2 * t.val - 1))⟩

def loopC : C(unitInterval, ℂ) :=
  ⟨loopCFun, Continuous.if_le
    (continuous_complex_mk ((continuous_const.mul continuous_subtype_val).sub continuous_const) continuous_const)
    (continuous_complex_mk
      (Real.continuous_cos.comp (continuous_const.mul ((continuous_const.mul continuous_subtype_val).sub continuous_const)))
      (Real.continuous_sin.comp (continuous_const.mul ((continuous_const.mul continuous_subtype_val).sub continuous_const))))
    continuous_subtype_val continuous_const (fun t ht => by
      have ht' : t.val = 1 / 2 := ht
      apply Complex.ext <;> simp [ht'] <;> norm_num)⟩

theorem loopC_mu (t : unitInterval) : mu (loopC t - c0) = 1 := by
  change mu (loopCFun t - c0) = 1; unfold loopCFun; split_ifs with ht
  · have hre : ((⟨4 * t.val - 1, 0⟩ : ℂ) - c0).re = 4 * t.val - 1 := by simp [c0]
    have him : ((⟨4 * t.val - 1, 0⟩ : ℂ) - c0).im = -1 / 2 := by simp [c0]; ring
    unfold mu; rw [hre, him]
    have hx : (4 * t.val - 1) ^ 2 ≤ 1 := by nlinarith [t.property.1]
    have hsq : Real.sqrt ((-1 / 2 : ℝ) ^ 2 + 3 * ((4 * t.val - 1) ^ 2 + (-1 / 2) ^ 2)) ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt (by nlinarith)
    rw [max_eq_left (by linarith)]; norm_num
  · let θ := Real.pi * (2 * t.val - 1)
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le (by linarith)) (by nlinarith [Real.pi_pos, t.property.2])
    have hre : ((⟨Real.cos θ, Real.sin θ⟩ : ℂ) - c0).re = Real.cos θ := by simp [c0]
    have him : ((⟨Real.cos θ, Real.sin θ⟩ : ℂ) - c0).im = Real.sin θ - 1 / 2 := by simp [c0]
    unfold mu; rw [hre, him]
    have hcs := Real.cos_sq_add_sin_sq θ
    have hrad : (Real.sin θ - 1 / 2) ^ 2 + 3 * (Real.cos θ ^ 2 + (Real.sin θ - 1 / 2) ^ 2) =
        (2 - Real.sin θ) ^ 2 := by nlinarith
    have h2s : 0 ≤ 2 - Real.sin θ := by linarith [Real.sin_le_one θ]
    rw [hrad, Real.sqrt_sq h2s, max_eq_right (by linarith)]; ring

theorem loopC_closed : loopC 0 = loopC 1 := by
  change loopCFun 0 = loopCFun 1; unfold loopCFun
  rw [if_pos (by norm_num), if_neg (by norm_num)]
  apply Complex.ext <;> simp <;> norm_num

theorem loopC_surj {p : ℂ} (hp : mu (p - c0) = 1) : ∃ t : unitInterval, loopC t = p := by
  have hle := (mu_le_iff_halfDisk (p - c0)).mp hp.le
  rw [sub_add_cancel] at hle
  have hnlt : ¬(0 < p.im ∧ p.re ^ 2 + p.im ^ 2 < 1) := by
    intro h; have := (mu_lt_iff_halfDisk (p - c0)).mpr (by rwa [sub_add_cancel]); linarith
  by_cases him0 : p.im = 0
  · have hre : -1 ≤ p.re ∧ p.re ≤ 1 :=
      ⟨by linarith [sq_nonneg (p.re + 1), sq_nonneg p.im, hle.2],
       by linarith [sq_nonneg (p.re - 1), sq_nonneg p.im, hle.2]⟩
    refine ⟨⟨(p.re + 1) / 4, by linarith, by linarith⟩, ?_⟩
    change loopCFun ⟨(p.re + 1) / 4, by linarith, by linarith⟩ = p
    rw [loopCFun, if_pos (by linarith)]; apply Complex.ext <;> simp [him0] <;> ring
  · have him_pos : 0 < p.im := lt_of_le_of_ne hle.1 (Ne.symm him0)
    have hcirc : p.re ^ 2 + p.im ^ 2 = 1 := le_antisymm hle.2 (by by_contra h; exact hnlt ⟨him_pos, not_le.mp h⟩)
    have hre_bd : -1 ≤ p.re ∧ p.re ≤ 1 :=
      ⟨by linarith [sq_nonneg (p.re + 1), sq_nonneg p.im, hle.2],
       by linarith [sq_nonneg (p.re - 1), sq_nonneg p.im, hle.2]⟩
    let a := Real.arccos p.re
    have ha0 : 0 ≤ a := Real.arccos_nonneg p.re
    have hapi : a ≤ Real.pi := Real.arccos_le_pi p.re
    have ha_pos : 0 < a := by
      by_contra h; push_neg at h; have ha0' : a = 0 := le_antisymm h ha0
      have hre1 : p.re = 1 := by rw [← Real.cos_arccos hre_bd.1 hre_bd.2]; change Real.cos a = 1; rw [ha0', Real.cos_zero]
      nlinarith
    let t : unitInterval := ⟨(1 + a / Real.pi) / 2, by positivity [Real.pi_pos],
      by have : a / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hapi; linarith⟩
    refine ⟨t, ?_⟩
    change loopCFun t = p
    rw [loopCFun, if_neg (by dsimp [t]; have : 0 < a / Real.pi := div_pos ha_pos Real.pi_pos; linarith)]
    have hth : Real.pi * (2 * t.val - 1) = a := by dsimp [t]; field_simp [Real.pi_pos.ne']; ring
    rw [hth, Real.cos_arccos hre_bd.1 hre_bd.2, Real.sin_arccos]
    apply Complex.ext
    · rfl
    · dsimp; rw [show 1 - p.re ^ 2 = p.im ^ 2 by linarith, Real.sqrt_sq hle.1]

theorem loopC_injOn : InjOn loopC {t : unitInterval | t.val < 1} := by
  intro t1 ht1 t2 ht2 heq
  change t1.val < 1 at ht1; change t2.val < 1 at ht2
  change loopCFun t1 = loopCFun t2 at heq; unfold loopCFun at heq
  split_ifs at heq with h1 h2 h2
  · apply Subtype.ext; have := congrArg Complex.re heq; dsimp at this; linarith
  · have hsin := congrArg Complex.im heq; dsimp at hsin
    have hp : 0 < Real.sin (Real.pi * (2 * t2.val - 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith)) (by nlinarith [Real.pi_pos, ht2])
    linarith
  · have hsin := congrArg Complex.im heq; dsimp at hsin
    have hp : 0 < Real.sin (Real.pi * (2 * t1.val - 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith)) (by nlinarith [Real.pi_pos, ht1])
    linarith
  · have hcos := congrArg Complex.re heq; dsimp at hcos
    have hinj := Real.injOn_cos (⟨mul_nonneg Real.pi_pos.le (by linarith), by nlinarith [Real.pi_pos, t1.property.2]⟩)
      (⟨mul_nonneg Real.pi_pos.le (by linarith), by nlinarith [Real.pi_pos, t2.property.2]⟩) hcos
    apply Subtype.ext; have := mul_left_cancel₀ Real.pi_pos.ne' hinj; linarith

def modelTowerCarrier : Set ModelFour :=
  {p | p.val.2 = 0 ∧ mu (⟨p.val.1 0, p.val.1 1⟩ - c0) ≤ 1 / 2 ∧ |p.val.1 2| ≤ 1 / 8 ∧ |p.val.1 3| ≤ 1 / 8}

def modelTargetRoot : C(OpenAttachingRegion unaryTree, ModelFour) :=
  ⟨fun z => toModelFour0 (modelRef (z.1.val, z.2.val)),
   continuous_toModelFour0.comp (modelRefHomeo.continuous.comp
     ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))⟩

def modelTargetFrame : C(OpenCollar unaryTree (r0 / 2), ModelFour) :=
  ⟨fun z => toModelFour0 (modelRef (z.val.1.val, z.val.2.val)),
   continuous_toModelFour0.comp (modelRefHomeo.continuous.comp
     ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))⟩

theorem modelTargetFrame_in_tower (z : OpenCollar unaryTree (r0 / 2)) :
    modelTargetFrame z ∈ modelTowerCarrier := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change mu (psiFun z.val.1.val - c0) ≤ 1 / 2
    rw [psiFun_mu]; have hle : ‖z.val.1.val‖ ≤ r0 := mem_closedBall_zero_iff.mp z.val.1.property
    exact (div_le_iff₀ (by positivity [r0_pos])).mpr (by linarith)
  · exact le_of_lt (lt_of_le_of_lt (Complex.abs_re_le_norm z.val.2.val) (mem_ball_zero_iff.mp z.val.2.property))
  · exact le_of_lt (lt_of_le_of_lt (Complex.abs_im_le_norm z.val.2.val) (mem_ball_zero_iff.mp z.val.2.property))

theorem modelTargetFrame_isEmbedding : IsEmbedding modelTargetFrame := by
  have h1 : IsEmbedding (fun z : OpenCollar unaryTree (r0 / 2) => (z.val.1.val, z.val.2.val)) :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
  have h2 : IsEmbedding toModelFour0 :=
    IsEmbedding.of_leftInverse (f := fun p : ModelFour => p.val.1) (fun _ => rfl)
      (continuous_fst.comp continuous_subtype_val) continuous_toModelFour0
  exact h2.comp (modelRefHomeo.isEmbedding.comp h1)

def modelGluedDisk : C(disk (2 * r0), ModelFour) :=
  ⟨fun z => toModelFour0 (modelRef (z.val, 0)),
   continuous_toModelFour0.comp (modelRefHomeo.continuous.comp (continuous_subtype_val.prodMk continuous_const))⟩

def modelOuterRay :
    OuterWhitneyRay r0 rModel modelGluedDisk (range (toModelFour0 ∘ dStd)) (range (toModelFour0 ∘ aStd)) where
  reference := modelRef
  collar := modelCollar
  center_domain z := ⟨trivial, modelRef_mem_U1 (by rw [norm_mul, Complex.norm_ofNat, mem_sphere_zero_iff_norm.mp z.property]) (by simp)⟩
  center_read z := rfl
  sample_domain z := ⟨trivial, modelRef_mem_U1 (by rw [norm_mul, Complex.norm_ofNat, mem_sphere_zero_iff_norm.mp z.property])
    (by rw [normalProbe, Complex.norm_real, Real.norm_of_nonneg (by unfold rModel; positivity)]; unfold rModel; norm_num)⟩
  sample_normal z := by
    change (normalProbe rModel).re = rModel / 2 ∧ (normalProbe rModel).im = 0
    simp [normalProbe]
  d_read x hx := by
    have hx2 : x ∈ U2 := ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
    rw [← dStd_mem_U2_iff hx2]
    constructor
    · rintro ⟨s, hs⟩; exact ⟨s, congrArg (fun p : ModelFour => p.val.1) hs⟩
    · rintro ⟨s, hs⟩; exact ⟨s, congrArg toModelFour0 hs⟩
  a_read x hx := by
    have hx2 : x ∈ U2 := ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
    rw [← aStd_mem_U2_iff hx2]
    constructor
    · rintro ⟨s, hs⟩; exact ⟨s, congrArg (fun p : ModelFour => p.val.1) hs⟩
    · rintro ⟨s, hs⟩; exact ⟨s, congrArg toModelFour0 hs⟩

def modelFramingRead :
    GenericSourceFramingRead (by linarith [r0_pos] : r0 / 2 < r0) modelTargetFrame
      rModel rModel_ok modelGluedDisk (range (toModelFour0 ∘ dStd)) (range (toModelFour0 ∘ aStd)) where
  outer := modelOuterRay
  tube := modelTube
  center_read z := ⟨⟨trivial, modelRef_mem_U1 z.property.2 (by simp)⟩, rfl⟩
  seam_in z := by
    have hz : ‖z.val‖ ≤ 2 * r0 := by
      have h1 : ‖z.val‖ = r0 := mem_sphere_zero_iff_norm.mp z.property
      linarith [r0_pos]
    have hw : ‖normalProbe rModel‖ < 1 / 4 := by
      rw [normalProbe, Complex.norm_real, Real.norm_of_nonneg (by unfold rModel; positivity)]; unfold rModel; norm_num
    exact ⟨⟨modelRef_mem_U1 hz hw, rfl⟩, trivial⟩
  outer_in z := ⟨⟨modelRef_mem_U1 (by rw [norm_mul, Complex.norm_ofNat, mem_sphere_zero_iff_norm.mp z.property]; exact le_rfl)
    (by rw [normalProbe, Complex.norm_real, Real.norm_of_nonneg (by unfold rModel; positivity)]; unfold rModel; norm_num), rfl⟩, trivial⟩
  seam_base z := by change (modelRefHomeo.symm (modelRefHomeo (z.val, normalProbe rModel))).1 = z.val; simp
  outer_base z := by change (modelRefHomeo.symm (modelRefHomeo (2 * z.val, normalProbe rModel))).1 = 2 * z.val; simp
  seam_nonzero z := by
    change (modelRefHomeo.symm (modelRefHomeo (z.val, normalProbe rModel))).2 ≠ 0
    rw [modelRefHomeo.symm_apply_apply]; unfold normalProbe rModel; norm_num
  outer_nonzero z := by
    change (modelRefHomeo.symm (modelRefHomeo (2 * z.val, normalProbe rModel))).2 ≠ 0
    rw [modelRefHomeo.symm_apply_apply]; unfold normalProbe rModel; norm_num

theorem modelFramingRead_defect_zero : modelFramingRead.defect = 0 := by
  unfold GenericSourceFramingRead.defect
  have heq : modelFramingRead.outerGauge = modelFramingRead.seamGauge := by
    ext z
    have h1 : normalValue modelFramingRead.tube modelFramingRead.outer.sample modelFramingRead.outer_in z =
        normalProbe rModel := by
      change (modelRefHomeo.symm (modelRefHomeo (2 * z.val, normalProbe rModel))).2 = normalProbe rModel; simp
    have h2 : normalValue modelFramingRead.tube (collarSeamProbe _ modelTargetFrame rModel rModel_ok)
        modelFramingRead.seam_in z = normalProbe rModel := by
      change (modelRefHomeo.symm (modelRefHomeo (z.val, normalProbe rModel))).2 = normalProbe rModel; simp
    change normalValue modelFramingRead.tube modelFramingRead.outer.sample modelFramingRead.outer_in z /
        ((‖normalValue modelFramingRead.tube modelFramingRead.outer.sample modelFramingRead.outer_in z‖ : ℝ) : ℂ) =
      normalValue modelFramingRead.tube (collarSeamProbe _ modelTargetFrame rModel rModel_ok) modelFramingRead.seam_in z /
        ((‖normalValue modelFramingRead.tube (collarSeamProbe _ modelTargetFrame rModel rModel_ok) modelFramingRead.seam_in z‖ : ℝ) : ℂ)
    rw [h1, h2]
  rw [heq, sub_self]

#print axioms loopC_mu
#print axioms loopC_surj
#print axioms loopC_injOn
#print axioms modelTargetFrame_isEmbedding
#print axioms modelFramingRead_defect_zero
end Poincare4D.H3Y.Model
