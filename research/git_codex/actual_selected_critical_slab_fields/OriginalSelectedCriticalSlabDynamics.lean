import SelectedCriticalSlabFields
import OriginalProtectedCriticalFlow

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualSelectedCriticalSlabFields
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ProperMorseHandleAttachment ProperMorseHandleCharts ProperJointHandles
open OriginalCountableMorseDecomposition BoundarySeparatedOriginalRealization
open RegularMorseSphereLevels RegularChartFamilyRefinement ActualCriticalSafeSlab
open ActualMorseLevelSpheres OriginalSmoothSphereTubes ActualRadialExteriorPatch
open OriginalSmoothBufferTransport RefinedHandleCollars RegularLevelSmoothTransport
open ActualCriticalBarrierFlow ActualCriticalBeltBarrier

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The original topological homotopy-sphere input produces ONE actual
boundary-separated refined realization and protected complete radial/exterior dynamics
at EVERY actual index-two stage chart, for every valid clearance radius.
No gap, singleton critical slab, whole-window end regularity, smooth puncture,
chart, field, or flow is an original endpoint assumption. Existing stage
frames and original buffer flows remain on this SAME realization.

This does not assert global handle cancellation, a product, Whitney disks,
DET or the original Poincare theorem. -/
theorem exists_original_selected_critical_slab_dynamics
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ cs : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := cs
      ∃ hs : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hs
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
          Set.InjOn R.function {x | IsCriticalPointAt nativeModel R.function x} ∧
          (∀ x, IsCriticalPointAt nativeModel R.function x →
            (∀ y : ({p}ᶜ : Set M), R.bottom_function y = R.function x →
              ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function y) ∧
            (∀ y : U, R.top_function y = R.function x →
              ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function y)) ∧
          HasOriginalStageFrames R ∧
          (∀ n, Nonempty (SmoothTransportFamily U R.function R.data.smooth
            (R.inputs.level n) (R.inputs.buffer n) (originalBufferBand R n))) ∧
          ∀ n (q : {x : CappedCylinder (U : Set ({p}ᶜ : Set M)) |
            R.function x ∈ Icc (R.inputs.buffer n) (R.inputs.level (n+1)) ∧
              IsCriticalPointAt nativeModel R.function x})
            (hq : (R.inputs.family n).interior.k q = 2)
            {ρ : ℝ} (_hρ : 0 < ρ)
            (_hρr : ρ < handleRadius (indexTwoChart ((R.inputs.family n).interior.D q) hq)),
            ∃ V : ActualRadialExteriorField
                (indexTwoChart ((R.inputs.family n).interior.D q) hq)
                (safeSlab (indexTwoChart ((R.inputs.family n).interior.D q) hq) ρ)
                (matchingAnnulus (indexTwoChart ((R.inputs.family n).interior.D q) hq) ρ),
              ∃ Φ : ActualRadialExteriorFlow V,
                let Dq := indexTwoChart ((R.inputs.family n).interior.D q) hq
                let ell := R.function q.val-handleHeight Dq
                let upper := R.function q.val+handleHeight Dq/2
                ∀ x, R.function x = ell →
                  x ∉ closedChartBall Dq (barrierRadius Dq ρ) →
                    (∀ t ∈ Icc (0 : ℝ) (upper-ell),
                      Φ.flow x t ∉ closedChartBall Dq (barrierRadius Dq ρ) ∧
                      Φ.flow x t ∈ safeSlab Dq ρ ∧
                      R.function (Φ.flow x t) = R.function x+t) ∧
                    R.function (Φ.flow x (upper-ell)) =
                      R.function q.val+(handleRadius Dq)^2/2 := by
  obtain ⟨cs,hs,U,⟨R₀⟩⟩ := exists_original_countable_morse_decomposition h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := cs
  let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hs
  obtain ⟨Rsep,hinj,hphysical,_hb,_ht,_hK,_hf₀,_hf₁,_hc,_hi⟩ :=
    exists_actual_boundary_separated_original_realization R₀
  let Rgood := refinedOriginalRealization Rsep
  refine ⟨cs,hs,U,Rgood,hinj,hphysical,?_,fun n => ⟨originalBufferTransport Rgood n⟩,?_⟩
  · intro n
    exact ⟨actual_stage_separation Rgood n,fun q =>
      ⟨refined_original_actual_framed_tubes Rsep n q,
        actual_refined_realization_has_handle_collars Rsep n q⟩⟩
  · intro n q hq ρ hρ hρr
    obtain ⟨V,⟨Φ⟩⟩ := exists_refined_joint_safe_slab_field_and_flow Rsep.data
      (Rsep.inputs.family n) hinj q hq (hphysical q.val q.property.2) hρ hρr
    refine ⟨V,Φ,?_⟩
    dsimp only
    intro x hx hav
    constructor
    · intro t ht
      exact ⟨flow_avoids_closed_barrier Φ Rgood.data hρ hρr x hx hav ht,
        flow_mem_safeSlab Φ Rgood.data hρ hρr x hx hav ht,
        flow_original_height_eq Φ Rgood.data hρ hρr x hx hav ht⟩
    · exact flow_reaches_original_outgoing Φ Rgood.data hρ hρr x hx hav

end Poincare4D.ActualSelectedCriticalSlabFields
