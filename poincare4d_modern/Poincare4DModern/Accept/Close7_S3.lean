import Poincare4DModern.Outer.BKKPR20_Step3_Close7_NeckFamilyAssembly5D
import Poincare4DModern.Accept.S3
import Poincare4DModern.Accept.A6b

/-!
# Close7 Acceptance File — Unconditional Closure of Frontier #7 & Step 3

Unconditionally discharges Frontier #7 (`Step3SelectedA7RawNeckProducerResidual5D`) and
the full Step 3 top-level obligation (`BKKPR20Step3Obligation5D_preparedSmoothNecks`)
on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, together
with the gated non-vacuity witness from `Accept/A6b.lean`.
-/

set_option autoImplicit false

namespace Poincare4DModern.Accept

open scoped Manifold ContDiff

/-- Unconditional proof of Frontier #7 (`Step3SelectedA7RawNeckProducerResidual5D`). -/
theorem close7_step3_selectedA7RawNeckProducer :
    Poincare4DModern.Outer.Step3SelectedA7RawNeckProducerResidual5D :=
  Poincare4DModern.Outer.step3SelectedA7RawNeckProducerResidual5D_Close7

/-- Unconditional proof of Step 3 (`BKKPR20Step3Obligation5D_preparedSmoothNecks`),
composing `close7_step3_selectedA7RawNeckProducer` with frozen `Accept.step3_closed`. -/
theorem close7_step3_closed :
    Poincare4DModern.Outer.BKKPR20Step3Obligation5D_preparedSmoothNecks :=
  Poincare4DModern.Accept.step3_closed close7_step3_selectedA7RawNeckProducer

/-- Non-vacuity witness for `Step3PreparedSmoothNeckWitness5D` (re-exported from `Accept/A6b`). -/
theorem close7_step3_nonvacuous :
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
  Poincare4DModern.Accept.step3PreparedSmoothNeckWitness_nonvacuous

end Poincare4DModern.Accept

#print axioms Poincare4DModern.Accept.close7_step3_selectedA7RawNeckProducer
#print axioms Poincare4DModern.Accept.close7_step3_closed
#print axioms Poincare4DModern.Accept.close7_step3_nonvacuous
