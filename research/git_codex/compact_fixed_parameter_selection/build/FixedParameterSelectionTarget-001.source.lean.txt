import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Basic

/-! A compact tube lemma application. The parameter selection is arbitrary:
no continuity of `a` is part of this contract. -/

set_option autoImplicit false
universe u v w

namespace Poincare4D.CompactFixedParameterSelection

/-- Joint continuity, compactness of the parameter, and a common fixed point
make arbitrary parameter selection continuous at a base point mapping there. -/
def compactFixedParameterSelectionTarget : Prop :=
  ∀ (K : Type u) (B : Type v) (Z : Type w)
    [TopologicalSpace K] [TopologicalSpace B] [TopologicalSpace Z] [CompactSpace K]
    (h : C(K × B, B)) (b₀ : B),
    (∀ k : K, h (k, b₀) = b₀) →
    ∀ (g : Z → B) (z₀ : Z), ContinuousAt g z₀ → g z₀ = b₀ →
    ∀ a : Z → K, ContinuousAt (fun z => h (a z, g z)) z₀

end Poincare4D.CompactFixedParameterSelection
