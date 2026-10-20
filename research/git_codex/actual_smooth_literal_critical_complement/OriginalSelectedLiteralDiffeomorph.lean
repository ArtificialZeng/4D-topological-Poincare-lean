import CanonicalLiteralDiffeomorph
import OriginalSelectedComplementDiffeomorph

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualSmoothLiteralCriticalComplement
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ProperMorseHandleAttachment ProperMorseHandleCharts ProperJointHandles
open OriginalCountableMorseDecomposition BoundarySeparatedOriginalRealization
open RegularMorseSphereLevels RegularChartFamilyRefinement ActualCriticalSafeSlab
open ActualMorseLevelSpheres OriginalSmoothSphereTubes ActualRadialExteriorPatch
open OriginalSmoothBufferTransport RefinedHandleCollars RegularLevelSmoothTransport
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ActualCriticalSurgeryComplement ActualIsolatedCriticalValueGap ActualGlobalCriticalSurgeryComplement
open ActualSelectedCriticalSlabFields OriginalSelectedCriticalComplementDiffeomorph

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Original homotopy-sphere data produce the SAME boundary-separated
realization and its actual refinement. The true endpoint regularities,
canonical full-level atlases and actual literal closed-tube-complement
diffeomorphism are outputs, with both physical end SET laws and both
actual flow/local branch evaluations. -/
theorem exists_original_selected_literal_tube_complement_diffeomorph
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
                    ∃E : incomingLiteralOpen hρ hρr ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ outgoingLiteralOpen hρ hρr,
                      (∀(x : incomingLiteralOpen hρ hρr) (_hx : x.val∈incomingExterior Dq (ρ:=ρ)),
                        (E x).val.val=Φ.flow x.val.val (upper-ell)) ∧
                      (∀(y : outgoingLiteralOpen hρ hρr)
                          (_hy : upperLevelToBelt Dq y.val∈outgoingExterior Dq (ρ:=ρ)),
                        (E.symm y).val.val=Φ.flow y.val.val (-(upper-ell))) ∧
                      (∀(x : incomingLiteralOpen hρ hρr) (hx : x.val∈incomingLocal Dq (ρ:=ρ)),
                        (E x).val.val=(actualMorseComplementHomeomorph Dq (ρ/2)
                          ⟨x.val,hx.1⟩).val.val) ∧
                      (∀(y : outgoingLiteralOpen hρ hρr)
                          (hy : upperLevelToBelt Dq y.val∈outgoingLocal Dq (ρ:=ρ)),
                        (E.symm y).val.val=((actualMorseComplementHomeomorph Dq (ρ/2)).symm
                          ⟨upperLevelToBelt Dq y.val,hy.1⟩).val.val) ∧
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
    obtain ⟨lo,up⟩ := selected_indexTwo_endpoint_regularities Rsep.data (Rsep.inputs.family n) q hq
    obtain ⟨F,⟨Φ⟩⟩ := exists_refined_joint_safe_slab_field_and_flow Rsep.data
      (Rsep.inputs.family n) hinj q hq (hphysical q.val q.property.2) hρ hρr
    refine ⟨lo,up,?_⟩
    let Dq := indexTwoChart ((R.inputs.family n).interior.D q) hq
    let _ := actualFullLevelSmoothChartedSpace U R.function R.data.smooth
      (R.function q.val-handleHeight Dq) (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
    let _ := actualFullLevelSmoothChartedSpace U R.function R.data.smooth
      (R.function q.val+handleHeight Dq/2) (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
    refine ⟨F,Φ,canonicalLiteralDiffeomorph R.data (R.inputs.family n) q hq hρ hρr Φ lo up,
      ?_,?_,?_,?_,?_,?_⟩
    · exact canonicalLiteralHomeomorph_apply_exterior R.data (R.inputs.family n) q hq hρ hρr Φ
    · exact canonicalLiteralHomeomorph_symm_apply_exterior R.data (R.inputs.family n) q hq hρ hρr Φ
    · exact canonicalLiteralHomeomorph_apply_local R.data (R.inputs.family n) q hq hρ hρr Φ
    · exact canonicalLiteralHomeomorph_symm_apply_local R.data (R.inputs.family n) q hq hρ hρr Φ
    · exact canonicalLiteralHomeomorph_ends R.data (R.inputs.family n) q hq hρ hρr Φ
    · exact canonicalLiteralHomeomorph_symm_ends R.data (R.inputs.family n) q hq hρ hρr Φ

end Poincare4D.ActualSmoothLiteralCriticalComplement
