import SmoothNormalInverseCoordinates

/-!
# Ambient regularity of a regular source curve into the actual boundary sphere

This is the bounded source-atlas composition helper for DS099.  It takes the
actual canonical `CellBoundary 3` atlas, an actual smooth map from that
boundary sphere into the ambient manifold, a source curve whose coefficient
map is globally `C^∞` in `EuclideanSpace ℝ (Fin 3)` with everywhere nonzero
derivative, and returns ambient `C^∞` smoothness of the composite together
with everywhere nonzero ambient tangent velocity at `1 : ℝ`.

The source curve is factorized through the actual canonical sphere atlas using
`cellBoundary3_factor_smooth`; no unrelated atlas is installed.  The
derivative-at-one bridge uses `cellBoundary3_val_smooth` and the chain rule,
so the source regularity is the honest coefficient-map derivative.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualAmbientRegularWhitneyBoundaryArcs
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts

/-- Composition of a smooth ambient map on the actual canonical boundary sphere
with a globally smooth, everywhere regular sphere curve is ambient smooth and
has everywhere nonzero tangent velocity. -/
theorem sphere_curve_comp_regular
    {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X]
    (e : CellBoundary 3 → X)
    (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hde : ∀ u, Function.Injective
      (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e u))
    (Γ : ℝ → CellBoundary 3)
    (hΓ : ContDiff ℝ ∞ (fun t => (Γ t : E3)))
    (hΓreg : ∀ t, deriv (fun s => (Γ s : E3)) t ≠ 0) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun t => e (Γ t)) ∧
      ∀ t, mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
        (fun s => e (Γ s)) t (1 : ℝ) ≠ 0 := by
  -- The coefficient map is smooth in the model, hence so is the source curve
  -- through the TRUE canonical `CellBoundary 3` factor.
  have hΓcm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E3) ∞
      (fun t => (Γ t : E3)) := hΓ.contMDiff
  have hΓfactor : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞
      (fun t => (⟨(Γ t : E3), (Γ t).property⟩ : CellBoundary 3)) :=
    cellBoundary3_factor_smooth (fun t => (Γ t : E3)) hΓcm
      (fun t => (Γ t).property)
  have hΓsm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ Γ := by
    simpa using hΓfactor
  constructor
  · exact he.comp hΓsm
  · intro t hzero
    have hzero' : (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
        (fun s => e (Γ s)) t) (1 : TangentSpace 𝓘(ℝ,ℝ) t) = 0 := hzero
    -- Chain rule for the ambient composite.
    have hcomp := mfderiv_comp (g := e) (f := Γ) (x := t)
      (he.mdifferentiableAt (by simp)) (hΓsm.mdifferentiableAt (by simp))
    have hcomp1 :
        mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun s => e (Γ s)) t
            (1 : TangentSpace 𝓘(ℝ,ℝ) t) =
          (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e (Γ t))
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) Γ t
              (1 : TangentSpace 𝓘(ℝ,ℝ) t)) := by
      change (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (e ∘ Γ) t)
          (1 : TangentSpace 𝓘(ℝ,ℝ) t) =
        (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e (Γ t))
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) Γ t
            (1 : TangentSpace 𝓘(ℝ,ℝ) t))
      rw [hcomp]
      rfl
    -- The source-manifold velocity at `1` vanishes.
    have hinner : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) Γ t
        (1 : TangentSpace 𝓘(ℝ,ℝ) t) = 0 := by
      refine hde (Γ t) ?_
      rw [hcomp1] at hzero'
      exact hzero'.trans (map_zero _).symm
    -- Composing with the true inclusion into `E3` would make the coefficient
    -- derivative vanish, contradicting the actual regularity hypothesis.
    have hval := mfderiv_comp (g := (Subtype.val : CellBoundary 3 → E3))
      (f := Γ) (x := t)
      (cellBoundary3_val_smooth.mdifferentiableAt (by simp))
      (hΓsm.mdifferentiableAt (by simp))
    have hval1 :
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E3) (fun s => (Γ s : E3)) t)
            (1 : TangentSpace 𝓘(ℝ,ℝ) t) =
          (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3)
            (Γ t)) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) Γ t
              (1 : TangentSpace 𝓘(ℝ,ℝ) t)) := by
      change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E3)
          ((Subtype.val : CellBoundary 3 → E3) ∘ Γ) t)
            (1 : TangentSpace 𝓘(ℝ,ℝ) t) =
        (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3)
          (Γ t)) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) Γ t
            (1 : TangentSpace 𝓘(ℝ,ℝ) t))
      rw [hval]
      rfl
    have hcoeff0 :
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E3) (fun s => (Γ s : E3)) t)
          (1 : TangentSpace 𝓘(ℝ,ℝ) t) = 0 := by
      rw [hval1, hinner, map_zero]
    have hderiv0 : deriv (fun s => (Γ s : E3)) t = 0 := by
      have hmf : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E3)
          (fun s => (Γ s : E3)) t)
            (1 : TangentSpace 𝓘(ℝ,ℝ) t) =
          deriv (fun s => (Γ s : E3)) t := by
        rw [mfderiv_eq_fderiv]
        rfl
      rw [← hmf]
      exact hcoeff0
    exact hΓreg t hderiv0

end Poincare4D.ActualAmbientRegularWhitneyBoundaryArcs
