import Mathlib.Topology.Homotopy.Contractible

/-! An actual retract of a space homotopy equivalent to a model is contractible
if every map from the model to the retract is nullhomotopic. The retraction and
nullhomotopies are explicit hypotheses of this general lemma. Their construction
for a punctured manifold is a separate geometric obligation. -/

noncomputable section
set_option autoImplicit false

open ContinuousMap

namespace Poincare4D.RetractionModelContractibility

universe u v w

/-- A genuine retraction transports the model's universal nullity to the
identity of the retract. No CW-type hypothesis is used. -/
theorem contractible_of_retraction_of_model_nullhomotopic
    {M : Type u} {N : Type v} {S : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace S]
    (s : C(N, M)) (r : C(M, N)) (hrs : r.comp s = ContinuousMap.id N)
    (h : M ≃ₕ S) (hnull : ∀ f : C(S, N), f.Nullhomotopic) :
    ContractibleSpace N := by
  have hmodel := hnull (r.comp h.invFun)
  have hnull' := hmodel.comp_left (h.toFun.comp s)
  have hreturn : ((r.comp h.invFun).comp (h.toFun.comp s)).Homotopic
      (ContinuousMap.id N) := by
    have hc := ((ContinuousMap.Homotopic.refl r).comp h.left_inv).comp
      (ContinuousMap.Homotopic.refl s)
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.comp_id,
      ContinuousMap.id_comp, hrs] using hc
  obtain ⟨y, hy⟩ := hnull'
  exact (contractible_iff_id_nullhomotopic N).mpr ⟨y, hreturn.symm.trans hy⟩

/-- Pointwise retraction data are enough; the equality of continuous maps is
proved from them rather than required as a separate topological premise. -/
theorem contractible_of_leftInverse_of_model_nullhomotopic
    {M : Type u} {N : Type v} {S : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace S]
    (s : C(N, M)) (r : C(M, N)) (hrs : Function.LeftInverse r s)
    (h : M ≃ₕ S) (hnull : ∀ f : C(S, N), f.Nullhomotopic) :
    ContractibleSpace N := by
  apply contractible_of_retraction_of_model_nullhomotopic s r _ h hnull
  ext x
  exact hrs x

end Poincare4D.RetractionModelContractibility

#print axioms Poincare4D.RetractionModelContractibility.contractible_of_retraction_of_model_nullhomotopic
#print axioms Poincare4D.RetractionModelContractibility.contractible_of_leftInverse_of_model_nullhomotopic
