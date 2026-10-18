import ActualSmoothingConsumer
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
set_option format.width 160
#check @PunctureSmoothing.Microbundle
#check @PunctureSmoothing.Microbundle.GermEquiv
#check @PunctureSmoothing.actualPunctureTangent
#check @PunctureSmoothing.actualPuncture_noncompact
#check @PunctureSmoothing.exists_actual_puncture_smoothing_of_microbundle_inputs
#check @PunctureSmoothing.poincare_of_actual_tangent_inputs_and_bare_proper_product
#print PunctureSmoothing.Microbundle.IsTrivial
#print PunctureSmoothing.actualPunctureTangent
#print PunctureSmoothing.actualPunctureTangent_eq_for_any_atlas
#print PunctureSmoothing.actualPuncture_chartAt
#print PunctureSmoothing.actualPuncture_noncompact
#print PunctureSmoothing.exists_actual_puncture_smoothing_of_microbundle_inputs
#print PunctureSmoothing.poincare_of_actual_tangent_inputs_and_bare_proper_product
#print Poincare4D.contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4
#print Poincare4D.secondCountableTopology_of_homotopyEquiv_sphere4
#check @Poincare4D.ProperRecognition.exists_proper_homotopy_equivalence_puncture
#check @Poincare4D.ActualProductConsumer.poincare_of_actual_smoothing_and_bare_proper_product
open Set Topology TopologicalSpace Poincare4D PunctureSmoothing
open scoped ContinuousMap Manifold ContDiff
example {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) : Nonempty ({p}ᶜ : Set M) := by
  let : ContractibleSpace ({p}ᶜ : Set M) := contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4 h p
  infer_instance
example : (tangentMicrobundle (E := Euclidean4) (M := Euclidean4)).IsTrivial :=
  euclidean4_tangent_isTrivial
example : ∃ c : ChartedSpace Euclidean4 Euclidean4,
    letI : ChartedSpace Euclidean4 Euclidean4 := c
    IsManifold (𝓘(ℝ, Euclidean4)) ∞ Euclidean4 := ⟨inferInstance, inferInstance⟩
