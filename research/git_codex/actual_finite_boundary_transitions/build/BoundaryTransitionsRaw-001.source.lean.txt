import BoundaryTransitionsTarget
set_option autoImplicit false
namespace Poincare4D.ActualFiniteBoundaryTransitions
/-- Frozen exact consumer; supplying the target must discharge every clause. -/
theorem exactRaw (h : boundaryTransitionsTarget) : boundaryTransitionsTarget := h
end Poincare4D.ActualFiniteBoundaryTransitions
