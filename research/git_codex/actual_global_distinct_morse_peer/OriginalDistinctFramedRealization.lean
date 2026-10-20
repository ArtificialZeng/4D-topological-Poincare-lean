import DistinctOriginalMorseRealization

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.OriginalSmoothBufferTransport
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition OriginalSmoothSphereTubes
open RegularMorseSphereLevels RefinedHandleCollars RegularLevelSmoothTransport

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The original homotopy sphere produces a genuinely rebuilt/refined
countable Morse source with globally distinct native critical values.
All families and source maps belong to the NEW function. This does not order
indices or place the original spheres at a common cancellation level. -/
theorem exists_original_distinct_framed_realization
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃hc : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃U : Opens ({p}ᶜ : Set M), ∃R : OriginalRealization U,
          Set.InjOn R.function {x | IsCriticalPointAt nativeModel R.function x} ∧
          HasOriginalStageFrames R ∧
          ∀n,Nonempty (SmoothTransportFamily U R.function R.data.smooth
            (R.inputs.level n) (R.inputs.buffer n) (originalBufferBand R n)) := by
  obtain ⟨c,hc,U,⟨R⟩⟩ := exists_original_countable_morse_decomposition h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  obtain ⟨R',hinj,_hb,_ht,_hK,_hf₀,_hf₁,_hc,_hi⟩ :=
    exists_actual_distinct_original_realization R
  let R'' := refinedOriginalRealization R'
  refine ⟨c,hc,U,R'',hinj,?_,fun n=>⟨originalBufferTransport R'' n⟩⟩
  intro n
  exact ⟨actual_stage_separation R'' n,fun q=>
    ⟨refined_original_actual_framed_tubes R' n q,
      actual_refined_realization_has_handle_collars R' n q⟩⟩

end Poincare4D.OriginalSmoothBufferTransport
