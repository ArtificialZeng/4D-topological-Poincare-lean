import ClosedSheetCore

noncomputable section
set_option autoImplicit false
open Set Function
namespace Poincare4D.ActualNativeClosedSheetLocalization

/-- Literal raw consumer. In the native Whitney application N is the original
compact sphere and e is the actual four-dimensional boundary chart. -/
theorem actual_native_closed_sheet_localization
    {N X E : Type} [TopologicalSpace N] [TopologicalSpace X] [TopologicalSpace E]
    [CompactSpace N] [T2Space X] (f : C(N, X)) (e : OpenPartialHomeomorph E X) :
    Continuous (localSheet f e) ∧ IsClosedMap (localSheet f e) ∧
    (∀ x : f ⁻¹' e.target, ∀ z : e.source,
      localSheet f e x = z ↔ f x.val = e z.val) ∧
    (∀ z : e.source, z ∈ range (localSheet f e) ↔ e z.val ∈ range f) ∧
    (∀ z : e.source,
      (fun x : f ⁻¹' e.target => x.val) '' (localSheet f e ⁻¹' {z}) =
        f ⁻¹' {e z.val}) :=
  nativeClosedSheetLocalizationTarget_holds f e

#print axioms Poincare4D.ActualNativeClosedSheetLocalization.actual_native_closed_sheet_localization
end Poincare4D.ActualNativeClosedSheetLocalization
