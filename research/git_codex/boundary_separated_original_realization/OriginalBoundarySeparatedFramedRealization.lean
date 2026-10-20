import BoundarySeparatedOriginalRealization

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.BoundarySeparatedOriginalRealization
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition OriginalSmoothSphereTubes OriginalSmoothBufferTransport
open RegularMorseSphereLevels RefinedHandleCollars RegularLevelSmoothTransport

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Original homotopy-sphere data internally produce ONE genuinely rebuilt,
refined actual countable Morse source whose native critical values are globally
distinct AND regular for both actual physical functions. All families/source
maps and stage geometry belong to the NEW function. This neither orders Morse
indices nor places the original spheres at a common cancellation level. -/
theorem exists_original_boundary_separated_framed_realization
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃hc : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃U : Opens ({p}ᶜ : Set M), ∃R : OriginalRealization U,
          Set.InjOn R.function {x | IsCriticalPointAt nativeModel R.function x} ∧
          (∀x,IsCriticalPointAt nativeModel R.function x →
            (∀y:({p}ᶜ:Set M),R.bottom_function y=R.function x →
              ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function y) ∧
            (∀y:U,R.top_function y=R.function x →
              ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function y)) ∧
          HasOriginalStageFrames R ∧
          ∀n,Nonempty (SmoothTransportFamily U R.function R.data.smooth
            (R.inputs.level n) (R.inputs.buffer n) (originalBufferBand R n)) := by
  obtain ⟨c,hc,U,⟨R⟩⟩ := exists_original_countable_morse_decomposition h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  obtain ⟨R',hinj,hphysical,_hb,_ht,_hK,_hf₀,_hf₁,_hc,_hi⟩ :=
    exists_actual_boundary_separated_original_realization R
  let R'' := refinedOriginalRealization R'
  refine ⟨c,hc,U,R'',hinj,hphysical,?_,fun n=>⟨originalBufferTransport R'' n⟩⟩
  intro n
  exact ⟨actual_stage_separation R'' n,fun q=>
    ⟨refined_original_actual_framed_tubes R' n q,
      actual_refined_realization_has_handle_collars R' n q⟩⟩

end Poincare4D.BoundarySeparatedOriginalRealization
