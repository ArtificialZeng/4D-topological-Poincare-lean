import SameOriginalSingletonDynamics

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.SameOriginalSingletonDynamics
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition OriginalSmoothBufferTransport
open BoundarySeparatedOriginalRealization RegularLevelSmoothTransport

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Original topological data internally select ONE new boundary-separated
Rgood, with its actual source geometry and buffers. EVERY genuine native
critical point then has a real singleton gradient flow in any surrounding
band, on exactly SAME Rgood.function. No point/function is moved again. -/
theorem exists_original_boundary_separated_singleton_dynamics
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
          (∀n,Nonempty (SmoothTransportFamily U R.function R.data.smooth
            (R.inputs.level n) (R.inputs.buffer n) (originalBufferBand R n))) ∧
          ∀q,IsCriticalPointAt nativeModel R.function q →
            ∀a b:ℝ,R.function q∈Ioo a b → Nonempty (SameSingletonDynamics R q a b) := by
  obtain ⟨c,hc,U,R,hinj,hphysical,hframes,hbuffer⟩ :=
    exists_original_boundary_separated_framed_realization h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  refine ⟨c,hc,U,R,hinj,hphysical,hframes,hbuffer,?_⟩
  intro q hq a b hqab
  exact exists_same_original_singleton_dynamics R hinj q hq (hphysical q hq) hqab

end Poincare4D.SameOriginalSingletonDynamics
