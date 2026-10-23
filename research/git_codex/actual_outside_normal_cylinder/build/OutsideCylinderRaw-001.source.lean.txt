import OutsideCylinderPorts
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOutsideNormalCylinder
open Set Metric Topology unitInterval GlobalSelfPlumbing

theorem actual_original_outside_cylinder :
∀ n : ℕ, ∃ H : (BoundaryOutside n × PositiveTime) ≃ₜ AwayOutside n,
    ∀ b t, (H (b,t) : FiniteKinkPorts.Outside n) =
      FiniteKinkRetraction.outsideHomotopy n (unitInterval.symm (unitTime t), b.val) :=
  originalOutsideNormalCylinderTarget_holds

theorem actual_original_trace_normalization :
∀ (n : ℕ) (a : FiniteKinkPorts.Trace n), (a.2.2 : Plane) ≠ 0 →
    ∃ (b : FiniteKinkPorts.Trace n) (t : PositiveTime),
      b.1 = a.1 ∧ b.2.1 = a.2.1 ∧ ‖(b.2.2 : Plane)‖ = normalRadius ∧
        FiniteKinkRetraction.traceContraction (unitInterval.symm (unitTime t)) b = a :=
  originalTraceNormalizationTarget_holds

end Poincare4D.ActualOutsideNormalCylinder
