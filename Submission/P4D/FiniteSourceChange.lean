import Submission.P4D.Port436
import Submission.P4D.FiniteCompactDeformation
import Submission.P4D.CompactIsotopyImage
import Submission.P4D.SourceReparametrization

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Metric Topology Function
open scoped ContinuousMap
open EdwardsKirbyUniformHandle EdwardsKirbyFiniteGluing
open EdwardsKirbyFiniteComposition EdwardsKirbyFiniteDeformation

namespace EdwardsKirbyLocalAmbientExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [LocallyCompactSpace E]

/-- The finite compact-set deformation supplies actual jointly continuous
source homeomorphisms. Image equality is proved by compact support and
connected time, rather than accepted as an input. -/
theorem exists_finite_source_change
    (h4 : Module.finrank ℝ E = 4)
    (U V : TopologicalSpace.Opens E) (C D : Set E)
    (hC : IsCompact C) (hCU : C ⊆ U) (hD : IsClosed D) (hDV : D ⊆ V)
    (Q : TopologicalSpace.Opens C(U,E)) (hQ : (originalInclusion U V).val ∈ Q) :
    ∃ T : Set E, IsCompact T ∧ T ⊆ U ∧
      ∃ Vplus : TopologicalSpace.Opens E,
        C ⊆ Vplus ∧ (∀ x ∈ D, x ∈ U → x ∈ Vplus) ∧
        ∃ F : LocalDeformation (originalMapForget U V) (originalMapForget U Vplus)
          (originalInclusion U V) (originalInclusion U Vplus),
          F.Controlled (uniformHandleControl Q)
            (protectedValues {x : U | x.val ∈ D ∨ x.val ∉ T}) ∧
          ∃ R : F.domain → U ≃ₜ U,
            Continuous (fun q : F.domain × U => R q.1 q.2) ∧
            Continuous (fun q : F.domain × U => (R q.1).symm q.2) ∧
            (∀ p x, p.val.val (R p x) = (F.endpoint p).val x) ∧
            (∀ p x, x.val ∈ D ∨ x.val ∉ T → R p x = x) ∧
            R ⟨originalInclusion U V,F.base_mem⟩ = Homeomorph.refl U := by
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  obtain ⟨T,hT,hTU,Vplus,hCV,hDVplus,F,hF⟩ :=
    exists_finite_compact_deformation h4 U V C D hC hCU hD hDV Q hQ
  let K : Set U := Subtype.val ⁻¹' T
  have hrT : T ⊆ range (Subtype.val : U → E) :=
    fun x hx => ⟨⟨x,hTU hx⟩,rfl⟩
  have hK : IsCompact K := U.isOpenEmbedding'.isEmbedding.isInducing.isCompact_preimage' hT hrT
  let f : C(F.domain × U,E) :=
    ⟨fun q => q.1.val.val q.2,
      continuous_eval.comp ((continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩
  let g : C(F.domain × U,E) :=
    ⟨fun q => (F.endpoint q.1).val q.2,
      continuous_eval.comp ((continuous_subtype_val.comp
        (F.endpoint.continuous.comp continuous_fst)).prodMk continuous_snd)⟩
  have hfi (p : F.domain) : Injective (fun x => f (p,x)) := p.val.property.1
  have hgi (p : F.domain) : Injective (fun x => g (p,x)) := (F.endpoint p).property.1
  have hrange (p : F.domain) : range (fun x => g (p,x)) = range (fun x => f (p,x)) := by
    let a : C(unitInterval × U,E) :=
      ⟨fun q => F.homotopy (q.1,p) q.2,
        continuous_eval.comp ((F.homotopy.continuous.comp
          (continuous_fst.prodMk continuous_const)).prodMk continuous_snd)⟩
    have hai (t : unitInterval) : Injective (fun x => a (t,x)) := (hF p t).1.1
    have ha0 (x : U) : a (0,x) = f (p,x) :=
      congrArg (fun m : C(U,E) => m x) (F.homotopy.map_zero_left p)
    have ha1 (x : U) : a (1,x) = g (p,x) :=
      congrArg (fun m : C(U,E) => m x) (F.homotopy.map_one_left p)
    have hafixed (t : unitInterval) (x : U) (hx : x ∉ K) : a (t,x) = a (0,x) := by
      rw [ha0]
      exact (hF p t).2 (Or.inr hx)
    have h := CompactIsotopyImage.range_eq_zero_of_compactly_supported U a hai K hK hafixed 1
    simpa only [ha0,ha1] using h
  obtain ⟨R,hR,hRi,hformula,hfix,hident⟩ :=
    CompactIsotopySource.exists_euclidean_source_homeomorph_family U f g hfi hgi hrange
  refine ⟨T,hT,hTU,Vplus,hCV,hDVplus,F,hF,R,hR,hRi,hformula,?_,?_⟩
  · intro p x hx
    apply hfix p x
    have he := (hF p 1).2 hx
    have hend := congrArg (fun m : C(U,E) => m x) (F.homotopy.map_one_left p)
    exact hend.symm.trans he
  · apply hident
    intro x
    change (F.endpoint ⟨originalInclusion U V,F.base_mem⟩).val x = x.val
    rw [F.endpoint_base]
    rfl

end EdwardsKirbyLocalAmbientExtension
