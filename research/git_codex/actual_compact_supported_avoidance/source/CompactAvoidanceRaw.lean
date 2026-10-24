import CompactAvoidanceTarget
set_option autoImplicit false
universe u v
namespace Poincare4D.ActualCompactSupportedAvoidance
theorem exactRaw (h : compactShellTarget.{u}) (g : compactAvoidanceTarget.{u,v}) :
    compactShellTarget.{u} ∧ compactAvoidanceTarget.{u,v} := ⟨h,g⟩
end Poincare4D.ActualCompactSupportedAvoidance
