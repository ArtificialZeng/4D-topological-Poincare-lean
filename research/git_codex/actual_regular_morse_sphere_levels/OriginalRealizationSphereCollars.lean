import ActualSphereRegularCollars
import OriginalCountableMorseDecomposition

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.RegularMorseSphereLevels
open DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport
open OriginalCountableMorseDecomposition

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

section ActualFamilies
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}

/-- Consume the actual interior chart of EVERY actual stage-family of the
already realized original countable Morse source. No chart selection, gap,
sphere-regularity or transport product is requested from the caller. -/
theorem originalRealization_all_sphere_regular_collars (R : OriginalRealization U) :
    ∀n (p : {x : CappedCylinder (U:Set P) |
      R.function x∈Icc (R.inputs.buffer n) (R.inputs.level (n+1)) ∧
        IsCriticalPointAt nativeModel R.function x}),
      ∃S : RegularSphereChart ((R.inputs.family n).interior.D p),
        Nonempty (SphereRegularCollars S) := by
  intro n p
  exact exists_original_sphere_regular_collars R.data ((R.inputs.family n).interior.D p)

end ActualFamilies

/-- ORIGINAL homotopy-sphere input to one actual realization with true
regular-level collars for the genuine smaller-chart spheres at EVERY
original stage critical point. The chart map/critical point are retained;
the smaller handle is not asserted identical to the old larger closed handle.
This is neither critical reordering nor a common-middle-level/Whitney or
cancellation theorem. -/
theorem exists_original_realization_with_regular_sphere_collars
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃hc : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃U : Opens ({p}ᶜ : Set M), ∃R : OriginalRealization U,
          ∀n (q : {x : CappedCylinder (U:Set ({p}ᶜ:Set M)) |
            R.function x∈Icc (R.inputs.buffer n) (R.inputs.level (n+1)) ∧
              IsCriticalPointAt nativeModel R.function x}),
            ∃S : RegularSphereChart ((R.inputs.family n).interior.D q),
              Nonempty (SphereRegularCollars S) := by
  obtain ⟨c,hc,U,⟨R⟩⟩ := exists_original_countable_morse_decomposition h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c,hc,U,R,originalRealization_all_sphere_regular_collars R⟩

end Poincare4D.RegularMorseSphereLevels
