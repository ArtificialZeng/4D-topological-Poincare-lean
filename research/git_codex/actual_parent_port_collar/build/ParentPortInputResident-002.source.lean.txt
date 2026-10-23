import ParentPortCollarTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualParentPortCollar
open Set Metric Topology unitInterval GlobalSelfPlumbing

def noncentralParameter (m : ℕ) : FiniteKinkPorts.OuterTorus m :=
  ((FiniteOuterCoordinates.circleCoordinate m).symm 0,
    ⟨((normalRadius/2:ℝ):ℂ),by rw [mem_closedBall_zero_iff]; norm_num [normalRadius]⟩)

theorem noncentralParameter_strict (m : ℕ) :
    0<‖((noncentralParameter m).2:Plane)‖ ∧
      ‖((noncentralParameter m).2:Plane)‖<normalRadius := by
  norm_num [noncentralParameter,normalRadius]

/-- A genuine noncentral original normal parameter of the actual one-port carrier. -/
theorem one_port_noncentral_resident :
    ∃ (k : Fin 1) (a : FiniteKinkPorts.OuterTorus 1),
      k=0 ∧ 0<‖(a.2:Plane)‖ ∧ ‖(a.2:Plane)‖<normalRadius :=
  ⟨0,noncentralParameter 1,rfl,noncentralParameter_strict 1⟩

#print axioms one_port_noncentral_resident
end Poincare4D.ActualParentPortCollar
