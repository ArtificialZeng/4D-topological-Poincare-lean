import FixedParameterSelectionTarget

set_option autoImplicit false
universe u v w
open Set Filter Topology

namespace Poincare4D.CompactFixedParameterSelection

/-- Compactness makes the common fixed-point estimate uniform in `k`.
The choice of `a z` is completely arbitrary, including at `z₀`. -/
theorem continuousAt_arbitrary_compact_selection
    {K : Type u} {B : Type v} {Z : Type w}
    [TopologicalSpace K] [TopologicalSpace B] [TopologicalSpace Z] [CompactSpace K]
    (h : C(K × B, B)) {b₀ : B} (hfix : ∀ k : K, h (k, b₀) = b₀)
    {g : Z → B} {z₀ : Z} (hg : ContinuousAt g z₀) (hg₀ : g z₀ = b₀)
    (a : Z → K) : ContinuousAt (fun z => h (a z, g z)) z₀ := by
  have hg' : Tendsto g (𝓝 z₀) (𝓝 b₀) := by simpa only [ContinuousAt, hg₀] using hg
  change Tendsto (fun z => h (a z, g z)) (𝓝 z₀) (𝓝 (h (a z₀, g z₀)))
  rw [hg₀, hfix]
  refine tendsto_def.2 ?_
  intro V hV
  have hall : ∀ᶠ b in 𝓝 b₀, ∀ k ∈ (univ : Set K), h (k, b) ∈ V :=
    isCompact_univ.eventually_forall_of_forall_eventually (fun k _ => by
      have hc : ContinuousAt (fun p : B × K => h (p.2, p.1)) (b₀, k) :=
        (h.continuous.comp continuous_swap).continuousAt
      exact hc (by simpa only [hfix] using hV))
  exact (hg'.eventually hall).mono (fun z hz => hz (a z) (mem_univ _))

/-- Producer at the complete frozen target. -/
theorem compactFixedParameterSelectionTarget_holds :
    compactFixedParameterSelectionTarget.{u,v,w} := by
  intro K B Z _ _ _ _ h b₀ hfix g z₀ hg hg₀ a
  exact continuousAt_arbitrary_compact_selection h hfix hg hg₀ a

end Poincare4D.CompactFixedParameterSelection
