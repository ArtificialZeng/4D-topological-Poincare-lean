import ActualHandleCollars
import ActualRefinedOriginalRealization

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.RefinedHandleCollars
open DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleAttachment
open OriginalCountableMorseDecomposition CountableMorseSupplier CountableBufferedAttachments
open RegularChartFamilyRefinement RegularMorseSphereLevels

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

section ActualRefinement
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}

/-- The S used here is EXACTLY the one used to build the source family's
actual chart. This equality is definitional, not an extra correspondence
hypothesis about a second shrunken chart. -/
theorem actual_refined_stage_chart_eq_selected (R : OriginalRealization U)
    (n : ℕ) (q) :
    (((refinedOriginalRealization R).inputs.family n).interior.D q)=
      (selectedSphereChart R.data (R.inputs.family n) q).chart := rfl

/-- Construct the same-side collars directly for the actual D in the
refined realization. Original g/levels/ends/source are not altered here. -/
def actualRefinedStageHandleCollars (R : OriginalRealization U) (n : ℕ) (q) :
    ActualHandleCollars (((refinedOriginalRealization R).inputs.family n).interior.D q) :=
  actualCollarsForGivenChart R.data (selectedSphereChart R.data (R.inputs.family n) q)

/-- Delta belongs to the SAME original chosen S, not to a new chart choice. -/
theorem actualRefinedStageHandleCollars_delta (R : OriginalRealization U)
    (n : ℕ) (q) :
    (actualRefinedStageHandleCollars R n q).δ=
      (selectedSphereChart R.data (R.inputs.family n) q).δ := rfl

/-- Both matching anchors are genuinely globally regular for the original
three strata. The same selected delta is used as in the ACTUAL collars. -/
theorem actual_refined_stage_anchors_regular (R : OriginalRealization U)
    (n : ℕ) (q) :
    RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function)
      (R.function q.val+(actualRefinedStageHandleCollars R n q).δ/2) ∧
    RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function)
      (R.function q.val-(actualRefinedStageHandleCollars R n q).δ/2) := by
  let S := selectedSphereChart R.data (R.inputs.family n) q
  have hu := sphere_positive_band_regular S _
    ⟨(regularSphereChart_levels S).2.1.le,le_rfl⟩
  have hl := sphere_negative_band_regular S _
    ⟨le_rfl,(regularSphereChart_levels S).2.2.1.le⟩
  rw [ActualIsolatedCriticalValueGap.original_bottom_restriction_eq R.data,
    ActualIsolatedCriticalValueGap.original_top_restriction_eq R.data] at hu hl
  exact ⟨hu,hl⟩

/-- All actual refined-stage charts admit actual attached collars, with no
new desired chart/product/family/regularity hypothesis. -/
theorem actual_refined_realization_has_handle_collars (R : OriginalRealization U) :
    ∀n (q : {x : CappedCylinder (U:Set P) |
      (refinedOriginalRealization R).function x∈Icc
        ((refinedOriginalRealization R).inputs.buffer n)
        ((refinedOriginalRealization R).inputs.level (n+1)) ∧
      IsCriticalPointAt nativeModel (refinedOriginalRealization R).function x}),
      Nonempty (ActualHandleCollars
        (((refinedOriginalRealization R).inputs.family n).interior.D q)) :=
  fun n q => ⟨actualRefinedStageHandleCollars R n q⟩

end ActualRefinement

/-- Original M/h/p yields ONE actual refined realization whose ACTUAL stage
handles carry both matching regular side collars. No parallel second S is
returned. Every anchor map, its actual energy and original-end iff are the
ActualHandleCollars methods for that SAME actual chart. -/
theorem exists_original_refined_realization_with_handle_collars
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
              (R.function q.val-handleHeight ((R.inputs.family n).interior.D q)) ∧
            Nonempty (ActualHandleCollars ((R.inputs.family n).interior.D q)) := by
  obtain ⟨c,hc,U,⟨R⟩⟩ := exists_original_countable_morse_decomposition h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  refine ⟨c,hc,U,refinedOriginalRealization R,?_⟩
  intro n q
  have hregular := refinedOriginalRealization_actual_levels_regular R n q
  exact ⟨hregular.1,hregular.2,actual_refined_realization_has_handle_collars R n q⟩

end Poincare4D.RefinedHandleCollars
