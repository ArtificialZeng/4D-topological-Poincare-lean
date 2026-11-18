import B2SOriginalMixedTarget

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment

private theorem hasFDerivAt_mixedBlock {E A M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] {x : E}
    {d : E → ℝ} (hd : DifferentiableAt ℝ d x) (hd0 : 0 < d x)
    {a : E → A} (ha : DifferentiableAt ℝ a x) (ha0 : a x ≠ 0)
    {m : E → M} {m' : E →L[ℝ] M} (hm : HasFDerivAt m m' x) (hm0 : m x = 0) :
    HasFDerivAt (fun z => (‖a z‖ / Real.sqrt
      (d z + Real.sqrt (d z ^ 2 + ‖a z‖ ^ 2 * ‖m z‖ ^ 2))) • m z)
      ((‖a x‖ / Real.sqrt (2 * d x)) • m') x := by
  let r := fun z => d z ^ 2 + ‖a z‖ ^ 2 * ‖m z‖ ^ 2
  let s := fun z => d z + Real.sqrt (r z)
  let c := fun z => ‖a z‖ / Real.sqrt (s z)
  have hr : DifferentiableAt ℝ r x := (hd.pow 2).add ((ha.norm_sq ℝ).mul (hm.differentiableAt.norm_sq ℝ))
  have hr0 : 0 < r x := by dsimp [r]; positivity
  have hs : DifferentiableAt ℝ s x := hd.add (hr.sqrt hr0.ne')
  have hs0 : 0 < s x := by dsimp [s]; positivity
  have ha' : DifferentiableAt ℝ (fun z => ‖a z‖) x := ha.norm ℝ ha0
  have hs' : DifferentiableAt ℝ (fun z => Real.sqrt (s z)) x := hs.sqrt hs0.ne'
  have hinv : DifferentiableAt ℝ (fun t : ℝ => t⁻¹) (Real.sqrt (s x)) :=
    (hasDerivAt_inv (Real.sqrt_pos.2 hs0).ne').differentiableAt
  have hc : DifferentiableAt ℝ c x := by
    simp only [c, div_eq_mul_inv]
    exact ha'.fun_mul (hinv.comp x hs')
  have he : s x = 2 * d x := by
    simp only [s, r, hm0, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero,
      Real.sqrt_sq hd0.le]
    ring
  have hder := hc.hasFDerivAt.smul hm
  change HasFDerivAt (c • m) _ x
  simpa only [hm0, ContinuousLinearMap.smulRight_zero, add_zero, c, he] using hder

/-- The lower lift on the original negative block, including the height variable. -/
theorem hasFDerivAt_lowerLift_neg {n k : ℕ} (hk : k ≤ n) {c s : ℝ}
    {y : Fin n → ℝ} (hs : c < s) (ha : posPart hk y ≠ 0) (hm : negPart hk y = 0) :
    HasFDerivAt (fun z : ℝ × (Fin n → ℝ) => negPart hk (LowerModel.modelLift hk c z.1 z.2))
      ((‖posPart hk y‖ / Real.sqrt (2 * (s - c))) •
        ((ModelField.negPartL hk).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)))) (s,y) := by
  have hd : DifferentiableAt ℝ (fun z : ℝ × (Fin n → ℝ) => z.1 - c) (s,y) :=
    differentiableAt_fst.sub_const _
  convert hasFDerivAt_mixedBlock hd (sub_pos.mpr hs)
    (((ModelField.posPartL hk).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))).differentiableAt)
    ha (((ModelField.negPartL hk).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))).hasFDerivAt)
    hm using 1
  · funext z
    unfold LowerModel.modelLift LowerModel.liftScale
    rw [ModelField.negPart_recombine]
    rfl
  · rfl

/-- The upper lift on the original positive block, including the height variable. -/
theorem hasFDerivAt_upperLift_pos {n k : ℕ} (hk : k ≤ n) {c s : ℝ}
    {y : Fin n → ℝ} (hs : s < c) (ha : negPart hk y ≠ 0) (hm : posPart hk y = 0) :
    HasFDerivAt (fun z : ℝ × (Fin n → ℝ) => posPart hk (UpperModel.modelLift hk c z.1 z.2))
      ((‖negPart hk y‖ / Real.sqrt (2 * (c - s))) •
        ((ModelField.posPartL hk).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)))) (s,y) := by
  have hd : DifferentiableAt ℝ (fun z : ℝ × (Fin n → ℝ) => c - z.1) (s,y) :=
    differentiableAt_fst.const_sub _
  convert hasFDerivAt_mixedBlock hd (sub_pos.mpr hs)
    (((ModelField.negPartL hk).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))).differentiableAt)
    ha (((ModelField.posPartL hk).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))).hasFDerivAt)
    hm using 1
  · funext z
    unfold UpperModel.modelLift UpperModel.liftScale
    rw [ModelField.posPart_recombine]
    rfl
  · rfl

end Poincare4D.B2S
