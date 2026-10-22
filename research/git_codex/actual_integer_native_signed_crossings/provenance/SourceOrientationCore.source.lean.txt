import SourceOrientationTarget
import Mathlib.LinearAlgebra.Basis.Fin

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Classical ContDiff
namespace Poincare4D.ActualSourceOrientation
open ActualBoundaryTwistStrip ActualMatchedWhitneyCollar ActualNativeTwistFitting
open ActualGlobalBoundaryTwistInsertion

/-- The actual total derivative of the original source coordinate map
`oldSource τ ε` at an arbitrary point `q`, computed from the literal
definitions `time` and `lowerRibbonSource`/`edgeScale` (no assumed
derivative and no copied function). -/
theorem actualSource_fderiv_eq (τ ε : ℝ) (q : ActualBoundaryTwistStrip.Plane) :
    fderiv ℝ (oldSource τ ε) q =
      ((ε • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ε * edgeScale (time τ ε q)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
         (ε^2 * q.2 * deriv edgeScale (time τ ε q)) •
           ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
  -- Scalar derivative of the first coordinate `time τ ε`.
  have htime_deriv : HasDerivAt (fun x : ℝ => 1/2 + ε*(x - τ)) ε q.1 := by
    have h : HasDerivAt (fun x : ℝ => x - τ) 1 q.1 := (hasDerivAt_id q.1).sub_const τ
    have h2 : HasDerivAt (fun x : ℝ => ε*(x - τ)) ε q.1 := by
      simpa using h.const_mul ε
    simpa using h2.const_add (1/2)
  have htime := htime_deriv.comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  -- Derivative of `edgeScale ∘ time`.
  have hscale_deriv : HasDerivAt edgeScale (deriv edgeScale (time τ ε q)) (time τ ε q) :=
    (edge_scale_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
  have hscale := hscale_deriv.comp_hasFDerivAt q htime
  -- Derivative of the second coordinate `ε*q.2`.
  have heps_deriv : HasDerivAt (fun x : ℝ => ε*x) ε q.2 := by
    have h : HasDerivAt (fun x : ℝ => ε*x) (ε*1) q.2 := (hasDerivAt_id q.2).const_mul ε
    simpa using h
  have heps := heps_deriv.comp_hasFDerivAt q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  -- Product rule for `edgeScale (time τ ε q) * (ε*q.2)`.
  have hprod := hscale.mul heps
  have hbody : HasFDerivAt (oldSource τ ε)
      ((ε • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((edgeScale ∘ time τ ε) q • ε • ContinuousLinearMap.snd ℝ ℝ ℝ +
         ((fun x : ℝ => ε*x) ∘ Prod.snd) q • deriv edgeScale (time τ ε q) • ε •
           ContinuousLinearMap.fst ℝ ℝ ℝ)) q := by
    have h := htime.prodMk hprod
    convert h using 2
    simp [oldSource, lowerRibbonSource, Function.comp_def, time]
  have hLeq : ((ε • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((edgeScale ∘ time τ ε) q • ε • ContinuousLinearMap.snd ℝ ℝ ℝ +
         ((fun x : ℝ => ε*x) ∘ Prod.snd) q • deriv edgeScale (time τ ε q) • ε •
           ContinuousLinearMap.fst ℝ ℝ ℝ))
      = ((ε • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ε * edgeScale (time τ ε q)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
         (ε^2 * q.2 * deriv edgeScale (time τ ε q)) •
           ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, smul_eq_mul, Function.comp_def, time]
    change (ε * w.1, edgeScale (1/2 + ε*(q.1-τ)) * (ε*w.2) +
        ε*q.2 * (deriv edgeScale (1/2 + ε*(q.1-τ)) * (ε*w.1))) =
      (ε * w.1, ε * edgeScale (1/2 + ε*(q.1-τ)) * w.2 +
        ε^2 * q.2 * deriv edgeScale (1/2 + ε*(q.1-τ)) * w.1)
    apply Prod.ext <;> ring
  rw [hbody.fderiv, hLeq]

/-- The actual original source map has, at every point, the explicitly
computed Fréchet derivative, the actual standard-product matrix, the actual
linear determinant, and (for positive `ε`) strictly positive determinant. -/
theorem actualSourceOrientationTarget_holds : actualSourceOrientationTarget := by
  intro τ ε q
  have hmain := actualSource_fderiv_eq τ ε q
  have hformula : ∀ w : ActualBoundaryTwistStrip.Plane,
      fderiv ℝ (oldSource τ ε) q w =
        (ε*w.1,ε^2*q.2*deriv edgeScale (time τ ε q)*w.1+
          ε*edgeScale (time τ ε q)*w.2) := by
    intro w
    rw [hmain]
    simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, smul_eq_mul]
    change (ε * w.1, (ε * edgeScale (time τ ε q)) * w.2 +
        (ε^2 * q.2 * deriv edgeScale (time τ ε q)) * w.1) =
      (ε * w.1, ε^2 * q.2 * deriv edgeScale (time τ ε q) * w.1 +
        ε * edgeScale (time τ ε q) * w.2)
    apply Prod.ext <;> ring
  have hmatrix : LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      (fderiv ℝ (oldSource τ ε) q : ActualBoundaryTwistStrip.Plane→ₗ[ℝ]ActualBoundaryTwistStrip.Plane)=
      (!![ε,0;ε^2*q.2*deriv edgeScale (time τ ε q),ε*edgeScale (time τ ε q)] :
        Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [hformula, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
        Module.Basis.coe_finTwoProd_repr]
  have hdet : LinearMap.det
      (fderiv ℝ (oldSource τ ε) q : ActualBoundaryTwistStrip.Plane→ₗ[ℝ]ActualBoundaryTwistStrip.Plane)=
      ε^2*edgeScale (time τ ε q) := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), hmatrix, Matrix.det_fin_two]
    simp
    ring
  have hpos : (0<ε → 0<LinearMap.det
      (fderiv ℝ (oldSource τ ε) q : ActualBoundaryTwistStrip.Plane→ₗ[ℝ]ActualBoundaryTwistStrip.Plane)) := by
    intro he
    rw [hdet]
    exact mul_pos (pow_pos he 2) (edge_scale_pos (time τ ε q))
  exact ⟨hformula, hmatrix, hdet, hpos⟩

end Poincare4D.ActualSourceOrientation
