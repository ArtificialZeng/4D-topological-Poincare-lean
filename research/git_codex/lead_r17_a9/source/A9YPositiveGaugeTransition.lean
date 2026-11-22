import A9YPositiveOffSupportFlatR2
import A9XPositiveSourceGauge6

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Metric Topology
open scoped ContDiff

namespace Poincare4D.A9Y
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (leftParameter rightParameter gap)
open ThreeStageSmoothAtlas (collarReal collarRadius1 collarRadius2)
open A9X

/-- Transition map from crossing-chart seam coordinates `(τ', y)` (`y = -d < 0`) to the
positively oriented swapped gauge coordinates `(r₂, r₁)` corresponding to `positiveSourceGauge`. -/
def seamToSwappedGauge (p : ℝ × ℝ) : ℝ × ℝ :=
  let ℓ' := 4 * gap * (p.1 - 1 / 4)
  let d := -p.2
  (collarRadius2 d (-ℓ'), collarRadius1 d (-ℓ'))

private theorem gap_val : gap = 1 / 8 := by norm_num [gap, normalRadius, portRadius]

/-- Exact compatibility between `positiveCollarDepth` and cont6's `positiveSourceGauge`. -/
theorem seamToSwappedGauge_eq_positiveSourceGauge (u ℓ : ℝ) (hu : u < 1) :
    let d := positiveCollarDepth u ℓ
    let ℓ' := (2 - u) * ℓ
    let τ' := (ℓ' - leftParameter false) / (rightParameter false - leftParameter false) / 2
    seamToSwappedGauge (τ', -d) =
      ((positiveSourceGauge (u, ℓ)).2, (positiveSourceGauge (u, ℓ)).1) := by
  intro d ℓ' τ'
  have hcol := positiveCollar_flat_eq u ℓ hu
  have hre1 : (collarReal false ((τ', 0), d)).1 =
      (u * normalRadius + (2 - u) * max (-ℓ) 0) • (Circle.exp (Real.pi / 2) : ℂ) :=
    congrArg Prod.fst hcol
  have hre2 : (collarReal false ((τ', 0), d)).2 =
      (u * normalRadius + (2 - u) * max ℓ 0) • (Circle.exp (Real.pi / 2) : ℂ) :=
    congrArg Prod.snd hcol
  have hℓ'_eq : 4 * gap * (τ' - 1 / 4) = ℓ' := by
    dsimp [τ']
    simp only [leftParameter, rightParameter, Bool.false_eq_true, ite_false]
    rw [gap_val]; ring
  have hw : rightParameter false - leftParameter false ≠ 0 :=
    (sub_pos.mpr (generatorParameter_width false)).ne'
  have hline : AffineMap.lineMap (leftParameter false) (rightParameter false) (2 * τ') = ℓ' := by
    rw [AffineMap.lineMap_apply_ring']; dsimp [τ']; field_simp [hw]; ring
  have hpi : -BoundaryPeriodicLocal.epsilon false * (Real.pi / 2) +
      BoundaryPeriodicLocal.phaseConstant false = Real.pi / 2 := by
    unfold BoundaryPeriodicLocal.epsilon BoundaryPeriodicLocal.phaseConstant
    simp only [Bool.false_eq_true, ite_false]; ring
  have hr1 : collarRadius1 d (-ℓ') = u * normalRadius + (2 - u) * max (-ℓ) 0 := by
    unfold collarReal ThreeStageSmoothAtlas.collarBase ThreeStageSmoothAtlas.collarAngle at hre1
    simp only [Bool.false_eq_true, ite_false, Complex.zero_re, Complex.zero_im, zero_div, add_zero,
      mul_zero, hline, circleExp_halfPi] at hre1
    have := congrArg Complex.im hre1
    simpa using this
  have hr2 : collarRadius2 d (-ℓ') = u * normalRadius + (2 - u) * max ℓ 0 := by
    unfold collarReal ThreeStageSmoothAtlas.collarBase ThreeStageSmoothAtlas.collarAngle at hre2
    simp only [Bool.false_eq_true, ite_false, Complex.zero_re, Complex.zero_im, zero_div, add_zero,
      mul_zero, hline, hpi, circleExp_halfPi] at hre2
    have := congrArg Complex.im hre2
    simpa using this
  unfold seamToSwappedGauge positiveSourceGauge
  simp only [neg_neg, hℓ'_eq, hr1, hr2]

/-- `seamToSwappedGauge` is `C^∞` everywhere on the parent half-plane `{p.2 < 0}`
(including across the corner line `τ' = 1/4`, `ℓ' = 0`). -/
theorem seamToSwappedGauge_smoothAt {p : ℝ × ℝ} (hp : p.2 < 0) :
    ContDiffAt ℝ ∞ seamToSwappedGauge p := by
  have hrad_pos : 0 < (-(4 * gap * (p.1 - 1 / 4))) ^ 2 + (-p.2) ^ 2 := by
    have h1 : 0 < (-p.2) ^ 2 := sq_pos_of_pos (neg_pos.mpr hp)
    positivity
  have hℓ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => -(4 * gap * (q.1 - 1 / 4))) := by fun_prop
  have hd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => -q.2) := by fun_prop
  have hsq : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (-(4 * gap * (q.1 - 1 / 4))) ^ 2 + (-q.2) ^ 2) :=
    (hℓ.pow 2).add (hd.pow 2)
  have hrt : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
      Real.sqrt ((-(4 * gap * (q.1 - 1 / 4))) ^ 2 + (-q.2) ^ 2)) p :=
    hsq.contDiffAt.sqrt hrad_pos.ne'
  unfold seamToSwappedGauge collarRadius2 collarRadius1
  refine ContDiffAt.prodMk ?_ ?_
  · exact (contDiffAt_const.add (((hℓ.neg.contDiffAt.add hrt).div_const 2))).sub hd.contDiffAt
  · exact (contDiffAt_const.add (((hℓ.contDiffAt.add hrt).div_const 2))).sub hd.contDiffAt

private theorem det_prod_clm (a b c d : ℝ) :
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)
    LinearMap.det L.toLinearMap = a * d - b * c := by
  intro L
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun f => (f 0, f 1)
      map_add' := fun p q => by ext i; fin_cases i <;> rfl
      map_smul' := fun r p => by ext i; fin_cases i <;> rfl
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl }
  let B : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.ofEquivFun e
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  simp [B, e, L, LinearMap.toMatrix_apply]

/-- `seamToSwappedGauge` has strictly positive Jacobian determinant everywhere on `{p.2 < 0}`
(`det = 4 * gap * (1 - d / (2 * √(ℓ'² + d²))) ≥ 1/4 > 0`). -/
theorem seamToSwappedGauge_det_pos {p : ℝ × ℝ} (hp : p.2 < 0) :
    0 < LinearMap.det (fderiv ℝ seamToSwappedGauge p).toLinearMap := by
  set ℓ' := 4 * gap * (p.1 - 1 / 4)
  set d := -p.2
  have hd_pos : 0 < d := neg_pos.mpr hp
  set rsq := (-ℓ') ^ 2 + d ^ 2
  have hrsq_pos : 0 < rsq := by positivity
  set s := Real.sqrt rsq
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrsq_pos
  have hd_le_s : d ≤ s := (Real.sqrt_sq hd_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg (-ℓ')]))
  let fx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let fy := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hℓ : HasFDerivAt (fun q : ℝ × ℝ => 4 * gap * (q.1 - 1 / 4)) ((4 * gap) • fx) p := by
    have h := (fx.hasFDerivAt.sub (hasFDerivAt_const (1 / 4 : ℝ) p)).const_mul (4 * gap)
    refine h.congr_fderiv ?_
    ext <;> simp [fx]
  have hnegℓ : HasFDerivAt (fun q : ℝ × ℝ => -(4 * gap * (q.1 - 1 / 4))) (-(4 * gap) • fx) p := by
    refine hℓ.neg.congr_fderiv ?_
    ext <;> simp [fx]
  have hd_fd : HasFDerivAt (fun q : ℝ × ℝ => -q.2) ((-1 : ℝ) • fy) p := by
    refine fy.hasFDerivAt.neg.congr_fderiv ?_
    ext <;> simp [fy]
  have hsq : HasFDerivAt (fun q : ℝ × ℝ => (-(4 * gap * (q.1 - 1 / 4))) ^ 2 + (-q.2) ^ 2)
      ((2 * ℓ' * (4 * gap)) • fx + (-2 * d) • fy) p := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => (-(4 * gap * (q.1 - 1 / 4))) ^ 2)
        ((2 * ℓ' * (4 * gap)) • fx) p := by
      refine ((hasDerivAt_pow 2 (-ℓ')).comp_hasFDerivAt p hnegℓ).congr_fderiv ?_
      ext <;> simp [fx]
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => (-q.2) ^ 2) ((-2 * d) • fy) p := by
      refine ((hasDerivAt_pow 2 d).comp_hasFDerivAt p hd_fd).congr_fderiv ?_
      ext <;> simp [fy]
    exact h1.add h2
  have hrt : HasFDerivAt (fun q : ℝ × ℝ =>
      Real.sqrt ((-(4 * gap * (q.1 - 1 / 4))) ^ 2 + (-q.2) ^ 2))
      (((ℓ' / s) * (4 * gap)) • fx + (-(d / s)) • fy) p := by
    refine ((Real.hasDerivAt_sqrt hrsq_pos.ne').comp_hasFDerivAt p hsq).congr_fderiv ?_
    ext <;> simp [s, fx, fy] <;> field_simp [hs_pos.ne']
  set a := (4 * gap) * (1 + ℓ' / s) / 2
  set b := 1 - d / (2 * s)
  set c := (4 * gap) * (-1 + ℓ' / s) / 2
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => collarRadius2 (-q.2) (-(4 * gap * (q.1 - 1 / 4))))
      (a • fx + b • fy) p := by
    have hdiv : HasFDerivAt (fun q : ℝ × ℝ =>
        (4 * gap * (q.1 - 1 / 4) + Real.sqrt ((-(4 * gap * (q.1 - 1 / 4))) ^ 2 + (-q.2) ^ 2)) / 2)
        ((1 / 2 : ℝ) • ((4 * gap) • fx + (((ℓ' / s) * (4 * gap)) • fx + (-(d / s)) • fy))) p := by
      have h := (hℓ.add hrt).const_mul (1 / 2 : ℝ)
      have heq : (fun q : ℝ × ℝ => (4 * gap * (q.1 - 1 / 4) +
          Real.sqrt ((-(4 * gap * (q.1 - 1 / 4))) ^ 2 + (-q.2) ^ 2)) / 2) =
          (fun q : ℝ × ℝ => (1 / 2 : ℝ) * (4 * gap * (q.1 - 1 / 4) +
          Real.sqrt ((-(4 * gap * (q.1 - 1 / 4))) ^ 2 + (-q.2) ^ 2))) := by
        funext q; ring
      rw [heq]; exact h
    have h0 := ((hasFDerivAt_const normalRadius p).add hdiv).sub hd_fd
    have hfun : (fun q : ℝ × ℝ => collarRadius2 (-q.2) (-(4 * gap * (q.1 - 1 / 4)))) =
        (fun q : ℝ × ℝ => normalRadius + (4 * gap * (q.1 - 1 / 4) +
          Real.sqrt ((-(4 * gap * (q.1 - 1 / 4))) ^ 2 + (-q.2) ^ 2)) / 2 - (-q.2)) := by
      funext q; unfold collarRadius2; simp
    rw [hfun]
    refine h0.congr_fderiv ?_
    ext <;> simp [a, b, fx, fy] <;> ring
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => collarRadius1 (-q.2) (-(4 * gap * (q.1 - 1 / 4))))
      (c • fx + b • fy) p := by
    have hdiv : HasFDerivAt (fun q : ℝ × ℝ =>
        (-(4 * gap * (q.1 - 1 / 4)) + Real.sqrt ((-(4 * gap * (q.1 - 1 / 4))) ^ 2 + (-q.2) ^ 2)) / 2)
        ((1 / 2 : ℝ) • (-(4 * gap) • fx + (((ℓ' / s) * (4 * gap)) • fx + (-(d / s)) • fy))) p := by
      have h := (hnegℓ.add hrt).const_mul (1 / 2 : ℝ)
      have heq : (fun q : ℝ × ℝ => (-(4 * gap * (q.1 - 1 / 4)) +
          Real.sqrt ((-(4 * gap * (q.1 - 1 / 4))) ^ 2 + (-q.2) ^ 2)) / 2) =
          (fun q : ℝ × ℝ => (1 / 2 : ℝ) * (-(4 * gap * (q.1 - 1 / 4)) +
          Real.sqrt ((-(4 * gap * (q.1 - 1 / 4))) ^ 2 + (-q.2) ^ 2))) := by
        funext q; ring
      rw [heq]; exact h
    have h0 := ((hasFDerivAt_const normalRadius p).add hdiv).sub hd_fd
    refine h0.congr_fderiv ?_
    ext <;> simp [c, b, fx, fy] <;> ring
  have hfd : HasFDerivAt seamToSwappedGauge ((a • fx + b • fy).prod (c • fx + b • fy)) p :=
    h1.prodMk h2
  rw [hfd.fderiv, det_prod_clm]
  have hdet_eq : a * b - b * c = (4 * gap) * b := by dsimp [a, c]; ring
  rw [hdet_eq, gap_val]
  have hb_pos : (1 / 2 : ℝ) ≤ b := by
    dsimp [b]
    have hdiv : d / (2 * s) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  linarith

end Poincare4D.A9Y
