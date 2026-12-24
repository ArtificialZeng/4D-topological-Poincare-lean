import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Accept.S3
import Submission.P4D.Poincare4DModern.Accept.A6b
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_Swarm_A7AttDuals5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_Swarm_NeckFamilyAssembly5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Step 3 Acceptance Target (Frontier #7 Closure + Non-Vacuity)

Closes Frontier #7 (`Step3SelectedA7RawNeckProducerResidual5D`) unconditionally and
transitively discharges `BKKPR20Step3Obligation5D_preparedSmoothNecks` via the
frozen gated reduction `Poincare4DModern.Accept.step3_closed`, alongside the
gated non-vacuity witness for `Step3PreparedSmoothNeckWitness5D` (Decisions 8–9).
-/

set_option autoImplicit false

open scoped Manifold ContDiff

/-- Unconditional proof of the A7 attaching-sphere geometric-dual producer. -/
theorem Poincare4DModern.Accept.swarm_step3_fingerMove :
    Poincare4DModern.Outer.Step3FingerMoveProducer_A7 :=
  Poincare4DModern.Outer.step3FingerMoveProducer_Swarm

/-- Unconditional proof of Frontier #7 (`Step3SelectedA7RawNeckProducerResidual5D`). -/
theorem Poincare4DModern.Accept.swarm_step3_selectedA7RawNeckProducer :
    Poincare4DModern.Outer.Step3SelectedA7RawNeckProducerResidual5D :=
  Poincare4DModern.Outer.step3SelectedA7RawNeckProducerResidual5D_Swarm

/-- Unconditional closure of Step 3 (`BKKPR20Step3Obligation5D_preparedSmoothNecks`). -/
theorem Poincare4DModern.Accept.swarm_step3_closed :
    Poincare4DModern.Outer.BKKPR20Step3Obligation5D_preparedSmoothNecks :=
  Poincare4DModern.Accept.step3_closed
    Poincare4DModern.Accept.swarm_step3_selectedA7RawNeckProducer

/-- Non-vacuity witness for the adopted Step 3 prepared smooth neck witness type
(Decisions 8–9), re-exported from gated `Poincare4DModern.Accept.A6b`. -/
theorem Poincare4DModern.Accept.swarm_step3_nonvacuous :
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

#print axioms Poincare4DModern.Accept.swarm_step3_fingerMove
#print axioms Poincare4DModern.Accept.swarm_step3_selectedA7RawNeckProducer
#print axioms Poincare4DModern.Accept.swarm_step3_closed
#print axioms Poincare4DModern.Accept.swarm_step3_nonvacuous
