import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A6_SmoothNeckNonVacuity5D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

theorem Poincare4DModern.Accept.step3PreparedSmoothNeckWitness_nonvacuous :
    ∃ (M : Type) (_ : MetricSpace M) (_ : SecondCountableTopology M)
      (_ : ChartedSpace Poincare4DModern.Core.Euc4 M)
      (_ : IsManifold (𝓘(ℝ, Poincare4DModern.Core.Euc4)) ∞ M)
      (r : M → Poincare4DModern.Core.HalfLine)
      (orient : Poincare4DModern.Core.SmoothOrientation4D M)
      (δ_det : Poincare4DModern.Core.ControlRadius)
      (ι₁ ι₂ χ : Type) (_ : Nonempty χ)
      (belt : ι₁ → Poincare4DModern.Outer.AnnularCInfFramedSphere M ∅)
      (att : ι₂ → Poincare4DModern.Outer.AnnularCInfFramedSphere M ∅)
      (perm : ι₁ ≃ ι₂) (p : ι₁ → M)
      (pairX : χ → ι₁) (pairY : χ → ι₂)
      (C : Poincare4DModern.Outer.SmoothOuterCollarSystem r
        (Poincare4DModern.Outer.step3CollarRadius δ_det)
        ι₁ ι₂ χ belt att perm p pairX pairY)
      (S_big : Poincare4DModern.Outer.AnnularSphereCollarDualSystem r
        (Poincare4DModern.Outer.step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ),
      Nonempty (Poincare4DModern.Outer.Step3PreparedSmoothNeckWitness5D orient C S_big) :=
  Poincare4DModern.Outer.step3PreparedSmoothNeckWitness_nonvacuous_A6

#print axioms Poincare4DModern.Accept.step3PreparedSmoothNeckWitness_nonvacuous
