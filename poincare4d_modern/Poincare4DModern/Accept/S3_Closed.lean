import Poincare4DModern.Accept.S3
import Poincare4DModern.Accept.A6b
import Poincare4DModern.Outer.BKKPR20_Step2_NonVacuity5D
import Poincare4DModern.Outer.BKKPR20_Step3_Close7_NeckAssembly5D

/-!
# Step 3 Unconditional Acceptance Module (`Accept/S3_Closed.lean`)

Unconditionally closes Frontier #7 (`Poincare4DModern.Outer.Step3SelectedA7RawNeckProducerResidual5D`)
and the active Step 3 obligation (`Poincare4DModern.Outer.BKKPR20Step3Obligation5D_preparedSmoothNecks`)
through the frozen gated reduction `Poincare4DModern.Accept.step3_closed`, via our Close7 pipeline:
- `Outer/BKKPR20_Step3_A7_AttDuals5D.lean` (`Accept/A7.lean`)
- `Outer/BKKPR20_Step3_Close7_GenericSpherePert5D.lean`
- `Outer/BKKPR20_Step3_Close7_GenericPartners5D.lean`
- `Outer/BKKPR20_Step3_Close7_NeckGuides5D.lean`
- `Outer/BKKPR20_Step3_Close7_NeckAssembly5D.lean`

Also re-exports the gated non-vacuity witness `step3PreparedSmoothNeckWitness_nonvacuous` (`Accept/A6b.lean`).
-/

set_option autoImplicit false

open scoped Manifold ContDiff

/-- Unconditional proof of Frontier #7 (`Step3SelectedA7RawNeckProducerResidual5D`) via Close7. -/
theorem Poincare4DModern.Accept.s3_selected_a7_closed :
    Poincare4DModern.Outer.Step3SelectedA7RawNeckProducerResidual5D :=
  Poincare4DModern.Outer.step3SelectedA7RawNeckProducerResidual5D_closed

/-- Unconditional closure of the active Step 3 obligation
(`BKKPR20Step3Obligation5D_preparedSmoothNecks`) through frozen `Accept.step3_closed`. -/
theorem Poincare4DModern.Accept.s3_unconditional_closed :
    Poincare4DModern.Outer.BKKPR20Step3Obligation5D_preparedSmoothNecks :=
  Poincare4DModern.Accept.step3_closed Poincare4DModern.Accept.s3_selected_a7_closed

/-- Non-vacuity witness for `Step3PreparedSmoothNeckWitness5D` (Decisions 8–9),
re-exported from gated `Accept/A6b.lean`. -/
theorem Poincare4DModern.Accept.s3_preparedSmoothNeckWitness_nonvacuous :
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

/-- Non-vacuity witness for the Step 3 input data (`BoundedSpreadPure23Data5D` and
`BKKPR20Step2Data5D` with both handle index types inhabited), re-exported from frozen
`Outer/BKKPR20_Step2_NonVacuity5D.lean`. -/
theorem Poincare4DModern.Accept.s3_step2_input_nonvacuous :
    ∃ S : Poincare4DModern.Outer.BoundedSpreadPure23Data5D isOpen_univ
        Poincare4DModern.Outer.w2ModelCappedEndData
        (Homeomorph.Set.univ Poincare4DModern.Core.Euc4)
        Poincare4DModern.Outer.w2ModelRadius,
      letI : ChartedSpace Poincare4DModern.Core.Euc4 (Poincare4DModern.Outer.BKKPR20MiddleLevel5D S) :=
        Poincare4DModern.Outer.regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
      letI : IsManifold (𝓘(ℝ, Poincare4DModern.Core.Euc4)) ∞ (Poincare4DModern.Outer.BKKPR20MiddleLevel5D S) :=
        (Poincare4DModern.Outer.regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
      ∃ (orient : Poincare4DModern.Core.SmoothOrientation4D (Poincare4DModern.Outer.BKKPR20MiddleLevel5D S))
        (A : Poincare4DModern.Outer.BKKPR20Step2Data5D isOpen_univ S.Wctrl orient),
        Nonempty A.ι ∧ Nonempty A.κ :=
  Poincare4DModern.Outer.bkkpr20_step2_data_nonvacuous

#print axioms Poincare4DModern.Accept.s3_selected_a7_closed
#print axioms Poincare4DModern.Accept.s3_unconditional_closed
#print axioms Poincare4DModern.Accept.s3_preparedSmoothNeckWitness_nonvacuous
#print axioms Poincare4DModern.Accept.s3_step2_input_nonvacuous
