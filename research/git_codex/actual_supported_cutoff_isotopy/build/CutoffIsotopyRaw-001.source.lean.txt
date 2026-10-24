import CutoffIsotopyTarget
set_option autoImplicit false
universe u v
namespace Poincare4D.ActualSupportedCutoffIsotopy
theorem exactRaw (h : cutoffIsotopyTarget.{u}) (g : compactIsotopyAvoidanceTarget.{u,v}) :
    cutoffIsotopyTarget.{u} ∧ compactIsotopyAvoidanceTarget.{u,v} := ⟨h,g⟩
end Poincare4D.ActualSupportedCutoffIsotopy
