import ActualSameOriginalHighStage

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.OriginalHighNativeStagePi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition OriginalSmoothBufferTransport
open BoundarySeparatedOriginalRealization RegularLevelSmoothTransport
open ActualNativeStageInclusionPi1

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Original Type0 topological data internally supply ONE Rgood, retaining
all actual source geometry/buffers. Every intrinsic-index>=3 native critical
point has arbitrarily small TRUE natural sublevel pi1 isomorphisms. No window,
chart-index equality, family, comparison or group isomorphism is an input.
Actual lower path connectedness remains honestly explicit. -/
theorem exists_original_high_native_stage_pi1
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M≃ₕSphere4) (p:M) :
    ∃c:ChartedSpace Euclidean4 ({p}ᶜ:Set M),
      let :ChartedSpace Euclidean4 ({p}ᶜ:Set M):=c
      ∃hc:IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ:Set M),
        let :IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ:Set M):=hc
        ∃U:Opens ({p}ᶜ:Set M),∃R:OriginalRealization U,
          InjOn R.function {x|IsCriticalPointAt nativeModel R.function x} ∧
          (∀x,IsCriticalPointAt nativeModel R.function x→
            (∀y:({p}ᶜ:Set M),R.bottom_function y=R.function x→
              ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function y) ∧
            (∀y:U,R.top_function y=R.function x→
              ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function y)) ∧
          HasOriginalStageFrames R ∧
          (∀n,Nonempty (SmoothTransportFamily U R.function R.data.smooth
            (R.inputs.level n) (R.inputs.buffer n) (originalBufferBand R n))) ∧
          ∀q,IsCriticalPointAt nativeModel R.function q→
            3≤morseIndex nativeModel R.function q→
            ∀a b:ℝ,R.function q∈Ioo a b→∀η:ℝ,0<η→
              ∃ℓ r:ℝ,∃hℓ:ℓ<R.function q,∃hr:R.function q<r,
                a<ℓ ∧ r<b ∧ r-ℓ≤η ∧ ℓ+r=2*R.function q ∧
                ∀_hPC:PathConnectedSpace (SublevelSpace R.function ℓ),
                  ∀x:SublevelSpace R.function ℓ,
                    Bijective (FundamentalGroup.map
                      (sublevelInclusion (g:=R.function) (hℓ.trans hr).le) x) := by
  obtain ⟨c,hc,U,R,hinj,hphysical,hframes,hbuffer⟩:=
    exists_original_boundary_separated_framed_realization h p
  let :ChartedSpace Euclidean4 ({p}ᶜ:Set M):=c
  let :IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ:Set M):=hc
  refine ⟨c,hc,U,R,hinj,hphysical,hframes,hbuffer,?_⟩
  intro q hq hk a b hqab η hη
  exact exists_same_original_high_native_stage_pi1 R hinj hphysical q hq hk a b hqab η hη

end Poincare4D.OriginalHighNativeStagePi1
