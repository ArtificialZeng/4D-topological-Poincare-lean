import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.LocalAtTarget

noncomputable section
set_option autoImplicit false
open Set Function
namespace Poincare4D.ActualNativeClosedSheetLocalization

/-- The actual sheet in chart coordinates. The source retains every original point
whose image lies in the chart target, and the codomain is the chart source subtype. -/
def localSheet {N X E : Type*} [TopologicalSpace N] [TopologicalSpace X]
    [TopologicalSpace E] (f : C(N, X)) (e : OpenPartialHomeomorph E X) :
    (f ⁻¹' e.target) → e.source :=
  fun x => e.toHomeomorphSourceTarget.symm (e.target.restrictPreimage f x)

/-- The compact original source makes the original sheet closed. Restriction to
an open chart is closed only into its relative target. No compactness of the
restricted source, global inverse extension, or new geometric assumption is used. -/
def nativeClosedSheetLocalizationTarget : Prop :=
  ∀ {N X E : Type} [TopologicalSpace N] [TopologicalSpace X] [TopologicalSpace E]
    [CompactSpace N] [T2Space X] (f : C(N, X)) (e : OpenPartialHomeomorph E X),
    Continuous (localSheet f e) ∧ IsClosedMap (localSheet f e) ∧
    (∀ x : f ⁻¹' e.target, ∀ z : e.source,
      localSheet f e x = z ↔ f x.val = e z.val) ∧
    (∀ z : e.source, z ∈ range (localSheet f e) ↔ e z.val ∈ range f) ∧
    (∀ z : e.source,
      (fun x : f ⁻¹' e.target => x.val) '' (localSheet f e ⁻¹' {z}) =
        f ⁻¹' {e z.val})

end Poincare4D.ActualNativeClosedSheetLocalization
