import ActualWhitneyCorners

noncomputable section
set_option autoImplicit false
open Filter
open scoped Manifold ContDiff Topology

namespace Poincare4D.WhitneyCircleLocalDerivativeHint

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- Evaluated derivatives agree under local equality. Mathlib's explicit
tangent-space cast has identity underlying function in the actual model. -/
theorem eventuallyEq_mfderiv_apply_one
    (f₁ f : ℝ → X) (t : ℝ) (h : f₁ =ᶠ[𝓝 t] f) :
    mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) f₁ t (1 : ℝ) =
      mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) f t (1 : ℝ) := by
  have hd := h.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := 𝓡∂ 4)
  have he := congrArg
    (fun L : ℝ →L[ℝ] TangentSpace (𝓡∂ 4) (f₁ t) => L (1 : ℝ)) hd
  change mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) f₁ t (1 : ℝ) =
    mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) f t (1 : ℝ) at he
  exact he

omit [IsManifold (𝓡∂ 4) ∞ X] in
theorem eventuallyEq_mfderiv_apply_one_ne_zero
    (f₁ f : ℝ → X) (t : ℝ) (h : f₁ =ᶠ[𝓝 t] f)
    (hv : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) f t (1 : ℝ) ≠ 0) :
    mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) f₁ t (1 : ℝ) ≠ 0 := by
  rw [eventuallyEq_mfderiv_apply_one f₁ f t h]
  exact hv

omit [IsManifold (𝓡∂ 4) ∞ X] in
theorem affine_mfderiv_apply_one_ne_zero
    (A : ℝ → X) (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hv : ∀ u : ℝ, mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A u (1 : ℝ) ≠ 0)
    (a b : ℝ) (ha : a ≠ 0) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun s => A (a*s+b)) t (1 : ℝ) ≠ 0 := by
  have hc : ContDiff ℝ ∞ (fun s : ℝ => a*s+b) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hd : HasDerivAt (fun s : ℝ => a*s+b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have hlin : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun s : ℝ => a*s+b) t (1 : ℝ) = a := by
    rw [mfderiv_eq_fderiv]
    change (fderiv ℝ (fun s : ℝ => a*s+b) t) (1 : ℝ) = a
    rw [fderiv_apply_one_eq_deriv, hd.deriv]
  have hchain := mfderiv_comp_apply (g := A) (f := fun s : ℝ => a*s+b) (x := t)
    (hA.mdifferentiableAt (by simp)) (hc.contMDiff.mdifferentiableAt (by simp)) (1 : ℝ)
  have hvalue : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun s => A (a*s+b)) t (1 : ℝ) =
      a • mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A (a*t+b) (1 : ℝ) := by
    calc
      _ = (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A (a*t+b))
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun s : ℝ => a*s+b) t (1 : ℝ)) := hchain
      _ = (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A (a*t+b)) a :=
        congrArg (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A (a*t+b)) hlin
      _ = a • mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A (a*t+b) (1 : ℝ) := by
        have hs := (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A (a*t+b)).map_smul a (1 : ℝ)
        change (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A (a*t+b)) (a * (1 : ℝ)) =
          a • mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A (a*t+b) (1 : ℝ) at hs
        simpa only [mul_one] using hs
  rw [hvalue]
  exact smul_ne_zero ha (hv (a*t+b))

end Poincare4D.WhitneyCircleLocalDerivativeHint
