import UpperSurgeryTraces
import OriginalSelectedComplementDiffeomorph

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualOriginalUpperSurgery
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ProperMorseHandleAttachment ProperMorseHandleCharts ProperJointHandles
open OriginalCountableMorseDecomposition BoundarySeparatedOriginalRealization
open RegularMorseSphereLevels RegularChartFamilyRefinement ActualCriticalSafeSlab
open ActualMorseLevelSpheres OriginalSmoothSphereTubes ActualRadialExteriorPatch
open OriginalSmoothBufferTransport RefinedHandleCollars RegularLevelSmoothTransport
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ActualCriticalSurgeryComplement ActualIsolatedCriticalValueGap
open ActualSelectedCriticalSlabFields OriginalSelectedCriticalComplementDiffeomorph
open ActualCriticalClosedTubeSeam ActualUpperSurgeryAdjunction

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Original homotopy-sphere input produces ONE explicit boundary-separated
realization and its SAME refinement. At every selected index-two stage the
actual field/complete flow and whole-upper surgery adjunction are outputs,
with all original copy/fiber/physical-end laws. No desired realization,
coverage, map, chart, smoothing or group-theoretic premise is added. -/
theorem exists_original_selected_upper_surgery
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
            RegularAt (g:=R.function)
                (f₀:=fun x:({p}ᶜ:Set M)=>R.function (bottom (U:Set ({p}ᶜ:Set M)) x))
                (f₁:=fun x:U=>R.function (top (U:Set ({p}ᶜ:Set M)) x)) ell ∧
              RegularAt (g:=R.function)
                  (f₀:=fun x:({p}ᶜ:Set M)=>R.function (bottom (U:Set ({p}ᶜ:Set M)) x))
                  (f₁:=fun x:U=>R.function (top (U:Set ({p}ᶜ:Set M)) x)) upper ∧
                ∃F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ),
                  ∃Φ : ActualRadialExteriorFlow F,
                    ∃E : surgeryAdjunction hρ hρr ≃ₜ FullLevel U R.function upper,
                      (∀x : incomingSeamComplement Dq (ρ:=ρ),
                        E (incomingCopy hρ hρr x)=
                          (closedSeamHomeomorph R.data (R.inputs.family n) q hq hρ hρr Φ x).val) ∧
                      (∀b : ClosedBeltBlock Dq (ρ:=ρ),
                        E (beltBlockCopy hρ hρr b)=closedBeltBlockMap hρ hρr b) ∧
                      (range (fun x : incomingSeamComplement Dq (ρ:=ρ)=>E (incomingCopy hρ hρr x)) ∪
                        range (fun b : ClosedBeltBlock Dq (ρ:=ρ)=>E (beltBlockCopy hρ hρr b))=univ) ∧
                      (∀(x : incomingSeamComplement Dq (ρ:=ρ)) (b : ClosedBeltBlock Dq (ρ:=ρ)),
                        E (incomingCopy hρ hρr x)=E (beltBlockCopy hρ hρr b) ↔
                          ∃w : SurgerySeam,x=attachingBoundaryMap hρ hρr w ∧ b=beltBoundaryInclusion Dq w) ∧
                      T2Space (surgeryAdjunction hρ hρr) ∧
                      (∀z : surgeryAdjunction hρ hρr,
                        ((E z).val∈range (bottom (U:Set ({p}ᶜ:Set M))) ↔
                          ∃x : incomingSeamComplement Dq (ρ:=ρ),
                            x.val.val∈range (bottom (U:Set ({p}ᶜ:Set M))) ∧ z=incomingCopy hρ hρr x) ∧
                        ((E z).val∈range (top (U:Set ({p}ᶜ:Set M))) ↔
                          ∃x : incomingSeamComplement Dq (ρ:=ρ),
                            x.val.val∈range (top (U:Set ({p}ᶜ:Set M))) ∧ z=incomingCopy hρ hρr x)) ∧
                      (∀y : FullLevel U R.function upper,
                        ((∃x : incomingSeamComplement Dq (ρ:=ρ),
                          x.val.val∈range (bottom (U:Set ({p}ᶜ:Set M))) ∧ E.symm y=incomingCopy hρ hρr x) ↔
                          y.val∈range (bottom (U:Set ({p}ᶜ:Set M)))) ∧
                        ((∃x : incomingSeamComplement Dq (ρ:=ρ),
                          x.val.val∈range (top (U:Set ({p}ᶜ:Set M))) ∧ E.symm y=incomingCopy hρ hρr x) ↔
                          y.val∈range (top (U:Set ({p}ᶜ:Set M))))) := by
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
    refine ⟨lo,up,F,Φ,upperSurgeryHomeomorph R.data (R.inputs.family n) q hq hρ hρr Φ,
      ?_,?_,?_,?_,?_,?_,?_⟩
    · exact upperSurgeryHomeomorph_incoming R.data (R.inputs.family n) q hq hρ hρr Φ
    · exact upperSurgeryHomeomorph_block R.data (R.inputs.family n) q hq hρ hρr Φ
    · apply eq_univ_of_forall
      intro y
      obtain ⟨z,rfl⟩ := (upperSurgeryHomeomorph R.data (R.inputs.family n) q hq hρ hρr Φ).surjective y
      obtain ⟨w,rfl⟩ := Quot.exists_rep z
      rcases w with b|x
      · exact Or.inr ⟨b,rfl⟩
      · exact Or.inl ⟨x,rfl⟩
    · intro x b
      rw [upperSurgeryHomeomorph_incoming,upperSurgeryHomeomorph_block]
      exact actual_cross_fiber_iff R.data (R.inputs.family n) q hq hρ hρr Φ x b
    · exact surgeryAdjunction_t2Space R.data (R.inputs.family n) q hq hρ hρr Φ
    · exact upperSurgeryHomeomorph_ends R.data (R.inputs.family n) q hq hρ hρr Φ
    · exact upperSurgeryHomeomorph_symm_ends R.data (R.inputs.family n) q hq hρ hρr Φ

end Poincare4D.ActualOriginalUpperSurgery
