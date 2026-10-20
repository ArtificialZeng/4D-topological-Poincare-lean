import SelectedEndpointDiffeomorph

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.OriginalSelectedCriticalComplementDiffeomorph
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ProperMorseHandleAttachment ProperMorseHandleCharts ProperJointHandles
open OriginalCountableMorseDecomposition BoundarySeparatedOriginalRealization
open RegularMorseSphereLevels RegularChartFamilyRefinement ActualCriticalSafeSlab
open ActualMorseLevelSpheres OriginalSmoothSphereTubes ActualRadialExteriorPatch
open OriginalSmoothBufferTransport RefinedHandleCollars RegularLevelSmoothTransport
open ActualCriticalSmoothComplementTransport ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary ActualIsolatedCriticalValueGap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Original topological homotopy-sphere input produces ONE explicitly
boundary-separated realization and its true refinement. At every selected
index-two stage, actual endpoint regularity, canonical endpoint atlases and
the original critical complement diffeomorphism are all OUTPUTS.
No opaque realization representation, second refinement, desired transport,
regular-band-through-q or endpoint-regularity input is used. -/
theorem exists_original_selected_critical_complement_diffeomorph
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ cs : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := cs
      ∃ hs : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hs
        ∃ U : Opens ({p}ᶜ : Set M), ∃ Rsep : OriginalRealization U,
          Set.InjOn Rsep.function {x | IsCriticalPointAt nativeModel Rsep.function x} ∧
          (∀x,IsCriticalPointAt nativeModel Rsep.function x →
            (∀y:({p}ᶜ:Set M),Rsep.bottom_function y=Rsep.function x→
              ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) Rsep.bottom_function y) ∧
            (∀y:U,Rsep.top_function y=Rsep.function x→
              ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) Rsep.top_function y)) ∧
          let R := refinedOriginalRealization Rsep
          HasOriginalStageFrames R ∧
          (∀n,Nonempty (SmoothTransportFamily U R.function R.data.smooth
            (R.inputs.level n) (R.inputs.buffer n) (originalBufferBand R n))) ∧
          ∀n (q : {x : CappedCylinder (U:Set ({p}ᶜ:Set M)) |
            R.function x∈Icc (R.inputs.buffer n) (R.inputs.level (n+1)) ∧
              IsCriticalPointAt nativeModel R.function x})
            (hq : (R.inputs.family n).interior.k q=2)
            {ρ:ℝ} (hρ:0<ρ)
            (hρr : ρ<handleRadius (indexTwoChart ((R.inputs.family n).interior.D q) hq)),
            let Dq := indexTwoChart ((R.inputs.family n).interior.D q) hq
            let ell := R.function q.val-handleHeight Dq
            let upper := R.function q.val+handleHeight Dq/2
            ∃lo : RegularAt (g:=R.function)
                (f₀:=fun x:({p}ᶜ:Set M)=>R.function (bottom (U:Set ({p}ᶜ:Set M)) x))
                (f₁:=fun x:U=>R.function (top (U:Set ({p}ᶜ:Set M)) x)) ell,
              ∃up : RegularAt (g:=R.function)
                  (f₀:=fun x:({p}ᶜ:Set M)=>R.function (bottom (U:Set ({p}ᶜ:Set M)) x))
                  (f₁:=fun x:U=>R.function (top (U:Set ({p}ᶜ:Set M)) x)) upper,
                let _ := actualFullLevelSmoothChartedSpace U R.function R.data.smooth ell
                  (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
                let _ := actualFullLevelSmoothChartedSpace U R.function R.data.smooth upper
                  (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
                ∃F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ),
                  ∃Φ : ActualRadialExteriorFlow F,
                    ∃E : (levelComplementOpen Dq hρ hρr ell) ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯
                        (levelComplementOpen Dq hρ hρr upper),
                      (∀x,(E x).val.val=Φ.flow x.val.val (upper-ell)) ∧
                      (∀y,(E.symm y).val.val=Φ.flow y.val.val (-(upper-ell))) ∧
                      (∀x,((E x).val.val∈range (bottom (U:Set ({p}ᶜ:Set M))) ↔
                          x.val.val∈range (bottom (U:Set ({p}ᶜ:Set M)))) ∧
                        ((E x).val.val∈range (top (U:Set ({p}ᶜ:Set M))) ↔
                          x.val.val∈range (top (U:Set ({p}ᶜ:Set M))))) ∧
                      (∀y,((E.symm y).val.val∈range (bottom (U:Set ({p}ᶜ:Set M))) ↔
                          y.val.val∈range (bottom (U:Set ({p}ᶜ:Set M)))) ∧
                        ((E.symm y).val.val∈range (top (U:Set ({p}ᶜ:Set M))) ↔
                          y.val.val∈range (top (U:Set ({p}ᶜ:Set M))))) := by
  obtain ⟨cs,hs,U,⟨R₀⟩⟩ := exists_original_countable_morse_decomposition h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := cs
  let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hs
  obtain ⟨Rsep,hinj,hphysical,_hb,_ht,_hK,_hf₀,_hf₁,_hc,_hi⟩ :=
    exists_actual_boundary_separated_original_realization R₀
  let R := refinedOriginalRealization Rsep
  refine ⟨cs,hs,U,Rsep,hinj,hphysical,?_,fun n=>⟨originalBufferTransport R n⟩,?_⟩
  · intro n
    exact ⟨actual_stage_separation R n,fun q=>
      ⟨refined_original_actual_framed_tubes Rsep n q,
        actual_refined_realization_has_handle_collars Rsep n q⟩⟩
  · intro n q hq ρ hρ hρr
    exact exists_refined_selected_canonical_complement_diffeomorph Rsep.data
      (Rsep.inputs.family n) hinj q hq (hphysical q.val q.property.2) hρ hρr

end Poincare4D.OriginalSelectedCriticalComplementDiffeomorph
