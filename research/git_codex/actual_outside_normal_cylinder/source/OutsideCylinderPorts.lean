import OutsideCylinderCore
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOutsideNormalCylinder
open Set Metric Topology unitInterval GlobalSelfPlumbing

/-- The original outside homotopy's zero-time ray ends in the ORIGINAL zero section. -/
theorem outside_ray_zero (n : ℕ) (b : BoundaryOutside n) :
    FiniteKinkRetraction.outsideHomotopy n (1,b.val) =
      (b.val.1, GlobalPlumbingCore.normalZero) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (1-(1:ℝ)) • (b.val.2 : Plane) = 0
    simp

theorem outside_ray_one (n : ℕ) (b : BoundaryOutside n) :
    FiniteKinkRetraction.outsideHomotopy n (0,b.val) = b.val := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (1-(0:ℝ)) • (b.val.2 : Plane) = (b.val.2 : Plane)
    simp

/-- Every nonzero original seam representative comes from its own original
boundary torus at one positive time; its actual label and base point are fixed. -/
def originalTraceNormalizationTarget : Prop :=
  ∀ (n : ℕ) (a : FiniteKinkPorts.Trace n), (a.2.2 : Plane) ≠ 0 →
    ∃ (b : FiniteKinkPorts.Trace n) (t : PositiveTime),
      b.1 = a.1 ∧ b.2.1 = a.2.1 ∧ ‖(b.2.2 : Plane)‖ = normalRadius ∧
        FiniteKinkRetraction.traceContraction (unitInterval.symm (unitTime t)) b = a

theorem originalTraceNormalizationTarget_holds : originalTraceNormalizationTarget := by
  intro n
  rintro ⟨label,z,w⟩ ha
  let x : AwayOutside n := ⟨FiniteKinkPorts.outsidePort ⟨label,(z,w)⟩,ha⟩
  refine ⟨⟨label,(z,(inverseBoundary x).val.2)⟩,inverseTime x,rfl,rfl,
    (inverseBoundary x).property,?_⟩
  have he := congrArg (fun y : AwayOutside n => y.val.2) (forward_inverse n x)
  apply congrArg (Sigma.mk label)
  apply Prod.ext
  · rfl
  · exact he

theorem outside_original_port {n : ℕ} (a : FiniteKinkPorts.Trace n) (t : PositiveTime) :
    FiniteKinkRetraction.outsideHomotopy n
      (unitInterval.symm (unitTime t), FiniteKinkPorts.outsidePort a) =
    FiniteKinkPorts.outsidePort
      (FiniteKinkRetraction.traceContraction (unitInterval.symm (unitTime t)) a) := rfl

end Poincare4D.ActualOutsideNormalCylinder
