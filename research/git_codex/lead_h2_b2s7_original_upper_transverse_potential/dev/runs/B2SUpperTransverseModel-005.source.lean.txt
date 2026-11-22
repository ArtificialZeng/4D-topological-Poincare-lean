import B2SUpperModelLift

noncomputable section
open Set Function
open scoped ContDiff RealInnerProductSpace

namespace Poincare4D.B2S.UpperTransverse

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse.CellAttachment

variable {n k : ℕ} (hk : k ≤ n) (e : EuclideanSpace ℝ (Fin k))

def qArc (y : Fin n → ℝ) : ℝ := ⟪negPart hk y, e⟫

def qPerp (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin k) :=
  negPart hk y - qArc hk e y • e

def qQuad (η : ℝ) (y : Fin n → ℝ) : ℝ :=
  η * ‖qPerp hk e y‖ ^ 2 - ‖posPart hk y‖ ^ 2

def qArcL : (Fin n → ℝ) →L[ℝ] ℝ := (innerSL ℝ e).comp (ModelField.negPartL hk)

def qPerpL : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  ModelField.negPartL hk - (qArcL hk e).smulRight e

@[simp] theorem qArcL_apply (y : Fin n → ℝ) : qArcL hk e y = qArc hk e y := by
  simp only [qArcL, qArc, ContinuousLinearMap.comp_apply, ModelField.negPartL_apply,
    innerSL_apply_apply, real_inner_comm]

@[simp] theorem qPerpL_apply (y : Fin n → ℝ) : qPerpL hk e y = qPerp hk e y := by
  simp [qPerpL, qPerp, ContinuousLinearMap.smulRight_apply]

theorem contDiff_qQuad (η : ℝ) : ContDiff ℝ ∞ (qQuad hk e η) := by
  have hp : ContDiff ℝ ∞ (fun z => ‖qPerpL hk e z‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (qPerpL hk e).contDiff
  have hn : ContDiff ℝ ∞ (fun z => ‖ModelField.posPartL hk z‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (ModelField.posPartL hk).contDiff
  have hfun : qQuad hk e η = (fun z => η * ‖qPerpL hk e z‖ ^ 2 - ‖ModelField.posPartL hk z‖ ^ 2) := by
    funext z
    simp [qQuad]
  rw [hfun]
  exact (contDiff_const.mul hp).sub hn

theorem hasFDerivAt_qQuad (η : ℝ) (y : Fin n → ℝ) :
    HasFDerivAt (qQuad hk e η)
      ((η * 2) • (innerSL ℝ (qPerp hk e y)).comp (qPerpL hk e) -
        2 • (innerSL ℝ (posPart hk y)).comp (ModelField.posPartL hk)) y := by
  have d := (((qPerpL hk e).hasFDerivAt (x := y)).norm_sq.const_mul η).sub
    ((ModelField.posPartL hk).hasFDerivAt (x := y)).norm_sq
  have hfun : qQuad hk e η = ((fun z => η * ‖qPerpL hk e z‖ ^ 2) -
      fun z => ‖ModelField.posPartL hk z‖ ^ 2) := by
    funext z
    simp [qQuad]
  rw [hfun]
  simpa only [qPerpL_apply, ModelField.posPartL_apply, mul_smul, two_smul, smul_add] using d

theorem fderiv_qQuad_apply (η : ℝ) (y w : Fin n → ℝ) :
    fderiv ℝ (qQuad hk e η) y w =
      2 * η * ⟪qPerp hk e y, qPerp hk e w⟫ - 2 * ⟪posPart hk y, posPart hk w⟫ := by
  rw [(hasFDerivAt_qQuad hk e η y).fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, qPerpL_apply, ModelField.posPartL_apply]
  ring

theorem fderiv_qQuad_modelField (η r : ℝ) (y : Fin n → ℝ) :
    fderiv ℝ (qQuad hk e η) y (ModelField.modelField k r y) =
      ModelField.theta r y * (2 * η * ‖qPerp hk e y‖ ^ 2 + 2 * ‖posPart hk y‖ ^ 2) := by
  have hp : qPerp hk e (ModelField.modelField k r y) = ModelField.theta r y • qPerp hk e y := by
    rw [← qPerpL_apply, ← qPerpL_apply]
    simp only [qPerpL, sub_apply, ContinuousLinearMap.smulRight_apply,
      qArcL_apply, ModelField.negPartL_apply, qArc, ModelField.negPart_modelField hk,
      inner_smul_left, RCLike.conj_to_real, smul_sub, smul_smul]
  rw [fderiv_qQuad_apply, hp, ModelField.posPart_modelField hk, inner_neg_right,
    inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

theorem qPerp_orthogonal (he : ‖e‖ = 1) (y : Fin n → ℝ) :
    ⟪qPerp hk e y, e⟫ = 0 := by
  simp [qPerp, qArc, inner_sub_left, inner_smul_left, he]

theorem qArc_recombine (he : ‖e‖ = 1) (t : ℝ) :
    qArc hk e (recombine hk (t • e) 0) = t := by
  simp [qArc, negPart_recombine, inner_smul_left, he]

theorem transverse_zero_iff (he : ‖e‖ = 1) (y : Fin n → ℝ) :
    (qPerp hk e y = 0 ∧ posPart hk y = 0) ↔ ∃ t : ℝ, y = recombine hk (t • e) 0 := by
  constructor
  · rintro ⟨hn, hp⟩
    refine ⟨qArc hk e y, ?_⟩
    have hneg : negPart hk y = qArc hk e y • e := sub_eq_zero.mp hn
    conv_lhs => rw [← recombine_decompose hk y]
    rw [hneg, hp]
  · rintro ⟨t, rfl⟩
    rw [qPerp, qArc_recombine hk e he, negPart_recombine, posPart_recombine, sub_self]
    exact ⟨rfl, rfl⟩

theorem fderiv_qQuad_modelField_eq_zero_iff {η r : ℝ} (hη : 0 < η) (hr : 0 < r)
    (he : ‖e‖ = 1) (y : Fin n → ℝ) :
    fderiv ℝ (qQuad hk e η) y (ModelField.modelField k r y) = 0 ↔
      ∃ t : ℝ, y = recombine hk (t • e) 0 := by
  rw [fderiv_qQuad_modelField, mul_eq_zero, or_iff_right (ModelField.theta_pos hr y).ne',
    ← transverse_zero_iff hk e he]
  constructor
  · intro h
    constructor
    · by_contra hn
      have hpos : 0 < 2 * η * ‖qPerp hk e y‖ ^ 2 := by positivity
      nlinarith [sq_nonneg ‖posPart hk y‖]
    · by_contra hn
      have hpos : 0 < ‖posPart hk y‖ ^ 2 := by positivity
      nlinarith [mul_nonneg hη.le (sq_nonneg ‖qPerp hk e y‖)]
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

theorem fderiv_qQuad_add_profile_axis (he : ‖e‖ = 1)
    (η μ : ℝ) {H : ℝ → ℝ} {v : ℝ} {y : Fin n → ℝ}
    (hH : HasDerivAt H v (qArc hk e y)) :
    fderiv ℝ (fun z => qQuad hk e η z + μ * H (qArc hk e z)) y (recombine hk e 0) = μ * v := by
  have hA : HasFDerivAt (qArc hk e) (qArcL hk e) y := by
    rw [← show (⇑(qArcL hk e)) = qArc hk e from funext (qArcL_apply hk e)]
    exact (qArcL hk e).hasFDerivAt
  have hh := (hasFDerivAt_qQuad hk e η y).add ((hH.comp_hasFDerivAt y hA).const_mul μ)
  change fderiv ℝ (qQuad hk e η + fun z => μ * (H ∘ qArc hk e) z) y (recombine hk e 0) = μ * v
  rw [hh.fderiv]
  have ha : qArc hk e (recombine hk e 0) = 1 := by
    simpa only [one_smul] using qArc_recombine hk e he 1
  have hp : qPerp hk e (recombine hk e 0) = 0 := by simp [qPerp, ha, negPart_recombine]
  simp [ContinuousLinearMap.comp_apply, hp, ha, posPart_recombine]

theorem exists_qPerp_ne_zero_of_two_le (hk2 : 2 ≤ k) :
    ∃ y : Fin n → ℝ, posPart hk y = 0 ∧ qPerp hk e y ≠ 0 := by
  let l : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ := (innerSL ℝ e).toLinearMap
  have hd := l.finrank_range_add_finrank_ker
  have hle : Module.finrank ℝ (LinearMap.range l) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range l)
  have hd' : Module.finrank ℝ (LinearMap.range l) + Module.finrank ℝ (LinearMap.ker l) = k := by
    simpa using hd
  have hne : LinearMap.ker l ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hd'
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hinner : ⟪u, e⟫ = 0 := by
    rw [real_inner_comm]
    exact LinearMap.mem_ker.mp hu
  refine ⟨recombine hk u 0, posPart_recombine hk u 0, ?_⟩
  simpa [qPerp, qArc, negPart_recombine, hinner] using hu0

theorem modelLift_on_ray (he : ‖e‖ = 1) {a c s : ℝ} (ha : 0 < a) (hs : s < c) :
    UpperModel.modelLift hk c s (recombine hk (a • e) 0) =
      recombine hk (Real.sqrt (2 * (c - s)) • e) 0 := by
  have hδ : 0 ≤ c - s := sub_nonneg.mpr hs.le
  have hscale : UpperModel.liftScale c s 0 = Real.sqrt (2 * (c - s)) := by
    unfold UpperModel.liftScale
    rw [add_zero, Real.sqrt_sq hδ]
    congr 1
    ring
  unfold UpperModel.modelLift
  simp only [negPart_recombine, posPart_recombine, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, hscale, smul_zero, norm_smul, Real.norm_of_nonneg ha.le, he, mul_one, smul_smul]
  congr 2
  field_simp

end Poincare4D.B2S.UpperTransverse
