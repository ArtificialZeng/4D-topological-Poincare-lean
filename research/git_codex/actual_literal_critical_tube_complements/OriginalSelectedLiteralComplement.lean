import LiteralTubeComplementHomeomorph
import OriginalSelectedComplementDiffeomorph

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualLiteralCriticalTubeComplements
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ProperMorseHandleAttachment ProperMorseHandleCharts ProperJointHandles
open OriginalCountableMorseDecomposition BoundarySeparatedOriginalRealization
open RegularMorseSphereLevels RegularChartFamilyRefinement ActualCriticalSafeSlab
open ActualMorseLevelSpheres OriginalSmoothSphereTubes ActualRadialExteriorPatch
open OriginalSmoothBufferTransport RefinedHandleCollars RegularLevelSmoothTransport
open ActualCriticalSurgeryComplement ActualIsolatedCriticalValueGap ActualGlobalCriticalSurgeryComplement
open ActualSelectedCriticalSlabFields OriginalSelectedCriticalComplementDiffeomorph

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The original homotopy-sphere data produce an explicit boundary-separated
realization and its selected refinement. At every index-two stage the actual
field, complete flow and literal closed-tube-complement homeomorphism are outputs.
No desired gluing, inverse agreement or endpoint regularity is assumed. -/
theorem exists_original_selected_literal_tube_complement_homeomorph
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
            {ρ:ℝ} (_hρ:0<ρ)
            (_hρr : ρ<handleRadius (indexTwoChart ((R.inputs.family n).interior.D q) hq)),
            let Dq := indexTwoChart ((R.inputs.family n).interior.D q) hq
            let ell := R.function q.val-handleHeight Dq
            let upper := R.function q.val+handleHeight Dq/2
            RegularAt (g:=R.function)
                (f₀:=fun x:({p}ᶜ:Set M)=>R.function (bottom (U:Set ({p}ᶜ:Set M)) x))
                (f₁:=fun x:U=>R.function (top (U:Set ({p}ᶜ:Set M)) x)) ell ∧
              RegularAt (g:=R.function)
                (f₀:=fun x:({p}ᶜ:Set M)=>R.function (bottom (U:Set ({p}ᶜ:Set M)) x))
                (f₁:=fun x:U=>R.function (top (U:Set ({p}ᶜ:Set M)) x)) upper ∧
              ∃F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ),
                ∃Φ : ActualRadialExteriorFlow F,
                  ∃H : incomingTubeComplement Dq (ρ:=ρ) ≃ₜ outgoingTubeComplement Dq (ρ:=ρ),
                    (∀(x : incomingTubeComplement Dq (ρ:=ρ)) (_hx : x.val∈incomingExterior Dq (ρ:=ρ)),
                      (H x).val.val=Φ.flow x.val.val (upper-ell)) ∧
                    (∀(y : outgoingTubeComplement Dq (ρ:=ρ)) (_hy : y.val∈outgoingExterior Dq (ρ:=ρ)),
                      (H.symm y).val.val=Φ.flow y.val.val (-(upper-ell))) ∧
                    (∀(x : incomingTubeComplement Dq (ρ:=ρ)) (hx : x.val∈incomingLocal Dq (ρ:=ρ)),
                      (H x).val.val=(actualMorseComplementHomeomorph Dq (ρ/2)
                        ⟨x.val,hx.1⟩).val.val) ∧
                    (∀(y : outgoingTubeComplement Dq (ρ:=ρ)) (hy : y.val∈outgoingLocal Dq (ρ:=ρ)),
                      (H.symm y).val.val=((actualMorseComplementHomeomorph Dq (ρ/2)).symm
                        ⟨y.val,hy.1⟩).val.val) ∧
                    (∀x,((H x).val.val∈range (bottom (U:Set ({p}ᶜ:Set M))) ↔
                        x.val.val∈range (bottom (U:Set ({p}ᶜ:Set M)))) ∧
                      ((H x).val.val∈range (top (U:Set ({p}ᶜ:Set M))) ↔
                        x.val.val∈range (top (U:Set ({p}ᶜ:Set M))))) ∧
                    (∀y,((H.symm y).val.val∈range (bottom (U:Set ({p}ᶜ:Set M))) ↔
                        y.val.val∈range (bottom (U:Set ({p}ᶜ:Set M)))) ∧
                      ((H.symm y).val.val∈range (top (U:Set ({p}ᶜ:Set M))) ↔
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
    refine ⟨lo,up,F,Φ,literalTubeComplementHomeomorph R.data (R.inputs.family n) q hq hρ hρr Φ,
      ?_,?_,?_,?_,?_,?_⟩
    · exact literalTubeComplementHomeomorph_apply_exterior R.data (R.inputs.family n) q hq hρ hρr Φ
    · exact literalTubeComplementHomeomorph_symm_apply_exterior R.data (R.inputs.family n) q hq hρ hρr Φ
    · exact literalTubeComplementHomeomorph_apply_local R.data (R.inputs.family n) q hq hρ hρr Φ
    · exact literalTubeComplementHomeomorph_symm_apply_local R.data (R.inputs.family n) q hq hρ hρr Φ
    · exact literalTubeComplementHomeomorph_ends R.data (R.inputs.family n) q hq hρ hρr Φ
    · exact literalTubeComplementHomeomorph_symm_ends R.data (R.inputs.family n) q hq hρ hρr Φ

end Poincare4D.ActualLiteralCriticalTubeComplements
