import FixedParameterSelectionTarget

set_option autoImplicit false
universe u v w

namespace Poincare4D.CompactFixedParameterSelection

/-- Literal consumer of the frozen statement, not a producer. -/
theorem exactRaw (H : compactFixedParameterSelectionTarget.{u,v,w})
    (K : Type u) (B : Type v) (Z : Type w)
    [TopologicalSpace K] [TopologicalSpace B] [TopologicalSpace Z] [CompactSpace K]
    (h : C(K × B, B)) (b₀ : B) (hfix : ∀ k : K, h (k, b₀) = b₀)
    (g : Z → B) (z₀ : Z) (hg : ContinuousAt g z₀) (hg₀ : g z₀ = b₀)
    (a : Z → K) : ContinuousAt (fun z => h (a z, g z)) z₀ :=
  H K B Z h b₀ hfix g z₀ hg hg₀ a

end Poincare4D.CompactFixedParameterSelection
