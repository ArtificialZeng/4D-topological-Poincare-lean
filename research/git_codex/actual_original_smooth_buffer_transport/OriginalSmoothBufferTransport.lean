import OriginalMorseSlabPartition
import ActualSmoothLevelTransport

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.OriginalSmoothBufferTransport
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition OriginalSmoothSphereTubes
open RegularLevelSmoothTransport RefinedHandleCollars

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U)

/-- Regularity of the entire actual old buffer, including both physical
ends, is supplied internally by the original countable Morse realization. -/
theorem originalBufferBand (n : ℕ) :
    RegularBand U R.function (R.inputs.level n) (R.inputs.buffer n) :=
  originalRegularBand R.data (R.inputs.regular n)
    (R.inputs.bottom_regular n) (R.inputs.top_regular n)

/-- One actual produced smooth dynamics/transport family on this original
buffer. It is not a smoothness assertion about an old chosen TOP collar. -/
def originalBufferTransport (n : ℕ) :
    SmoothTransportFamily U R.function R.data.smooth
      (R.inputs.level n) (R.inputs.buffer n) (originalBufferBand R n) :=
  Classical.choice (exists_original_morse_smooth_level_transport R.data
    (R.inputs.regular n) (R.inputs.bottom_regular n) (R.inputs.top_regular n))

/-- Existing original finite geometry is retained on exactly the returned R. -/
def HasOriginalStageFrames : Prop := ∀n,
    HasActualStageSeparation R n ∧
    ∀q : {x : CappedCylinder (U:Set P) |
      R.function x∈Icc (R.inputs.buffer n) (R.inputs.level (n+1)) ∧
        IsCriticalPointAt nativeModel R.function x},
      HasActualFramedSphereTubes ((R.inputs.family n).interior.D q) ∧
      Nonempty (ActualHandleCollars ((R.inputs.family n).interior.D q))

/-- Original topological input to ONE same actual realization carrying
genuine continuous sphere normal data AND all original buffer smooth flows.
No external smoothing, global regularity, frame or desired flow is an input.
Critical intervals are not claimed to be product collars. -/
theorem exists_original_realization_with_smooth_buffer_transports
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃hc : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃U : Opens ({p}ᶜ : Set M), ∃R : OriginalRealization U,
          HasOriginalStageFrames R ∧
          ∀n, Nonempty (SmoothTransportFamily U R.function R.data.smooth
            (R.inputs.level n) (R.inputs.buffer n) (originalBufferBand R n)) := by
  obtain ⟨c,hc,U,R,hR⟩ :=
    exists_original_realization_with_continuous_normal_frames h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c,hc,U,R,hR,fun n => ⟨originalBufferTransport R n⟩⟩

end Poincare4D.OriginalSmoothBufferTransport
