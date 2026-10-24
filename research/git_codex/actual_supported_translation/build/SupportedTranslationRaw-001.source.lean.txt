import SupportedTranslationTarget
set_option autoImplicit false
universe u v
namespace Poincare4D.ActualSupportedTranslation
theorem exactRaw (h : supportedTranslationTarget.{u}) (g : supportedAvoidanceTarget.{u,v}) :
    supportedTranslationTarget.{u} ∧ supportedAvoidanceTarget.{u,v} := ⟨h,g⟩
end Poincare4D.ActualSupportedTranslation
