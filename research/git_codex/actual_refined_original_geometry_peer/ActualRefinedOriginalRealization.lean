import OriginalRealizationSphereCollars
import ActualRefinedMorseDecomposition

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.RegularMorseSphereLevels
open DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleAttachment
open OriginalCountableMorseDecomposition CountableMorseSupplier
open CountableBufferedAttachments RegularChartFamilyRefinement

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

section Refinement
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}

/-- Reconstruct the actual source realization with the TRUE refined families.
Only families and their dependent source realization change. Original W, g,
both physical ends, levels/buffers, exhaustion and proper controls remain.
This does not assert equality of old/new source colimits. -/
def refinedOriginalRealization (R : OriginalRealization U) : OriginalRealization U :=
  { R with
    inputs := refinedMorseInputs R.data R.inputs
    realization := actualCountableHomeomorph (refinedMorseInputs R.data R.inputs)
      R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline
    realization_eq := rfl
    point := fun _ _ => rfl
    ends := actualCountableHomeomorph_ends (refinedMorseInputs R.data R.inputs)
      R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline
    closed_stages := colimitInclusion_closedEmbedding (refinedMorseInputs R.data R.inputs)
      R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline }

theorem refinedOriginalRealization_same_original (R : OriginalRealization U) :
    (refinedOriginalRealization R).function=R.function ∧
    (refinedOriginalRealization R).inputs.level=R.inputs.level ∧
    (refinedOriginalRealization R).inputs.buffer=R.inputs.buffer ∧
    (refinedOriginalRealization R).exhaustion=R.exhaustion ∧
    (refinedOriginalRealization R).bottom_retraction=R.bottom_retraction ∧
    (refinedOriginalRealization R).top_retraction=R.top_retraction :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Global regularity now concerns the actual charts IN the reconstructed
source tower, not merely a parallel smaller-chart certificate. -/
theorem refinedOriginalRealization_actual_levels_regular (R : OriginalRealization U) :
    ∀n (p : {x : CappedCylinder (U:Set P) |
      (refinedOriginalRealization R).function x∈Icc
        ((refinedOriginalRealization R).inputs.buffer n)
        ((refinedOriginalRealization R).inputs.level (n+1)) ∧
      IsCriticalPointAt nativeModel (refinedOriginalRealization R).function x}),
      RegularAt (g:=(refinedOriginalRealization R).function)
        (f₀:=(refinedOriginalRealization R).bottom_function)
        (f₁:=(refinedOriginalRealization R).top_function)
        ((refinedOriginalRealization R).function p.val+
          (handleRadius (((refinedOriginalRealization R).inputs.family n).interior.D p))^2/2) ∧
      RegularAt (g:=(refinedOriginalRealization R).function)
        (f₀:=(refinedOriginalRealization R).bottom_function)
        (f₁:=(refinedOriginalRealization R).top_function)
        ((refinedOriginalRealization R).function p.val-
          handleHeight (((refinedOriginalRealization R).inputs.family n).interior.D p)) :=
  fun n p => refinedMorseInputs_sphere_levels_regular R.data R.inputs n p

end Refinement

/-- Original topological homotopy-sphere input to a genuine refined actual
countable Morse realization with globally regular sphere levels in EVERY
actual stage-family. No external S/D/chart/gap/family or regularity input.
Neither common-middle-level positioning nor Whitney/cancellation is claimed. -/
theorem exists_original_refined_realization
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
            RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function)
              (R.function q.val+(handleRadius ((R.inputs.family n).interior.D q))^2/2) ∧
            RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function)
              (R.function q.val-handleHeight ((R.inputs.family n).interior.D q)) := by
  obtain ⟨c,hc,U,⟨R⟩⟩ := exists_original_countable_morse_decomposition h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c,hc,U,refinedOriginalRealization R,
    refinedOriginalRealization_actual_levels_regular R⟩

end Poincare4D.RegularMorseSphereLevels
