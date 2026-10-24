import PastingCore

noncomputable section
set_option autoImplicit false
universe u v
namespace Poincare4D.ActualC3CompactPasting
open Set Topology unitInterval

theorem compactPastingTarget_holds : compactPastingTarget.{u,v} := by
  intro X Y _ _ f U K h hf hU hK hKU hh hzero hrel
  exact exists_pasted_homotopy f U K h hf hU hK hKU hh hzero hrel

/-- Literal general raw consumer, preserving exactly the topological hypotheses. -/
theorem compactPasting_raw :
  ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (U K : Set X) (h : I × U → Y),
    Continuous f → IsOpen U → IsClosed K → K ⊆ U → Continuous h →
    (∀ x : U, h (0,x) = f x) →
    (∀ (s : I) (x : U), (x:X) ∉ K → h (s,x) = f x) →
    ∃ G : I × X → Y, Continuous G ∧
      (∀ (s : I) (x : U), G (s,(x:X)) = h (s,x)) ∧
      (∀ (s : I) (x : X), x ∉ K → G (s,x) = f x) ∧
      (∀ x : X, G (0,x) = f x) := compactPastingTarget_holds

end Poincare4D.ActualC3CompactPasting
#print axioms Poincare4D.ActualC3CompactPasting.compactPastingTarget_holds
#print axioms Poincare4D.ActualC3CompactPasting.compactPasting_raw
