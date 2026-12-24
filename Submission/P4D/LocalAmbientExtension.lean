import Submission.P4D.Port436
import Submission.P4D.FiniteSourceChange
import Submission.P4D.OpenSubsetIdentityExtension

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

/-- Actual local ambient extension near inclusion, with one compact support
and one common open agreement neighborhood of the original compact set. -/
theorem exists_local_ambient_extension
    (h4 : Module.finrank ℝ E = 4)
    (U V : TopologicalSpace.Opens E) (C D : Set E)
    (hC : IsCompact C) (hCU : C ⊆ U) (hD : IsClosed D) (hDV : D ⊆ V) :
    ∃ T : Set E, IsCompact T ∧ T ⊆ U ∧
      ∃ P : TopologicalSpace.Opens (OriginalEmbeddings U V),
        ∃ hi : originalInclusion U V ∈ P,
          ∃ G : (P × E) ≃ₜ (P × E),
            (∀ z, (G z).1 = z.1) ∧
            (∀ x, (G (⟨originalInclusion U V,hi⟩,x)).2 = x) ∧
            (∀ p x, x ∈ D ∨ x ∉ T → (G (p,x)).2 = x) ∧
            ∃ N : TopologicalSpace.Opens E,
              C ⊆ N ∧ ∃ hNU : (N : Set E) ⊆ U,
                ∀ (p : P) (x : N), (G (p,x.val)).2 = p.val.val ⟨x.val,hNU x.property⟩ := by
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  obtain ⟨T,hT,hTU,Vplus,hCV,_,F,_,R,hR,hRi,hformula,hfix,hident⟩ :=
    exists_finite_source_change h4 U V C D hC hCU hD hDV ⊤ (mem_univ _)
  let f : C(F.domain × U,E) :=
    ⟨fun q => q.1.val.val q.2,
      continuous_eval.comp ((continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩
  let g : C(F.domain × U,E) :=
    ⟨fun q => (F.endpoint q.1).val q.2,
      continuous_eval.comp ((continuous_subtype_val.comp
        (F.endpoint.continuous.comp continuous_fst)).prodMk continuous_snd)⟩
  let Cs : Set U := Subtype.val ⁻¹' C
  have hCs : IsCompact Cs := U.isOpenEmbedding'.isEmbedding.isInducing.isCompact_preimage'
    hC (fun x hx => ⟨⟨x,hCU hx⟩,rfl⟩)
  obtain ⟨Psmall,hp,Nsmall,hCN,hagree⟩ :=
    CompactIsotopySource.exists_inverse_agreement_neighborhood U Vplus Cs hCs
      (fun _ hx => hCV hx) ⟨originalInclusion U V,F.base_mem⟩ f g
      (fun p => p.val.property.1) (fun _ => rfl)
      (fun p x hx => (F.endpoint p).property.2 x hx) R hformula
  obtain ⟨S,hS,hSi,_,hSin,hSfix,hSid⟩ :=
    OpenSubsetHomeomorph.exists_identityExtension U hT.isClosed hTU R hR hRi
      (fun p x hx => hfix p x (Or.inr hx))
  let P : TopologicalSpace.Opens (OriginalEmbeddings U V) :=
    ⟨Subtype.val '' (Psmall : Set F.domain),
      F.domain.isOpenEmbedding'.isOpenMap _ Psmall.isOpen⟩
  have hPF : (P : Set (OriginalEmbeddings U V)) ⊆ F.domain := by
    rintro x ⟨p,_,rfl⟩
    exact p.property
  let b : C(P,F.domain) :=
    ⟨fun p => ⟨p.val,hPF p.property⟩,continuous_subtype_val.subtype_mk _⟩
  have hb (p : P) : b p ∈ Psmall := by
    obtain ⟨q,hq,he⟩ := p.property
    have he' : b p = q := Subtype.ext he.symm
    exact he' ▸ hq
  have hi : originalInclusion U V ∈ P :=
    ⟨⟨originalInclusion U V,F.base_mem⟩,hp,rfl⟩
  let A : P → E ≃ₜ E := fun p => (S (b p)).symm
  have hA : Continuous (fun q : P × E => A q.1 q.2) :=
    hSi.comp ((b.continuous.comp continuous_fst).prodMk continuous_snd)
  have hAi : Continuous (fun q : P × E => (A q.1).symm q.2) :=
    hS.comp ((b.continuous.comp continuous_fst).prodMk continuous_snd)
  let G := CompactIsotopySource.familyTotalHomeomorph A hA hAi
  let N : TopologicalSpace.Opens E :=
    ⟨Subtype.val '' (Nsmall : Set U), U.isOpenEmbedding'.isOpenMap _ Nsmall.isOpen⟩
  have hNU : (N : Set E) ⊆ U := by
    rintro x ⟨y,_,rfl⟩
    exact y.property
  refine ⟨T,hT,hTU,P,hi,G,fun _ => rfl,?_,?_,N,?_,hNU,?_⟩
  · intro x
    change (S (b ⟨originalInclusion U V,hi⟩)).symm x = x
    have hb0 : b ⟨originalInclusion U V,hi⟩ =
        ⟨originalInclusion U V,F.base_mem⟩ := rfl
    rw [hb0,hSid _ hident]
    rfl
  · intro p x hx
    change (S (b p)).symm x = x
    rcases hx with hxD | hxT
    · by_cases hxU : x ∈ U
      · rw [hSin (b p) x hxU]
        have hr := hfix (b p) ⟨x,hxU⟩ (Or.inl hxD)
        have hinv := congrArg (R (b p)).symm hr
        rw [(R (b p)).symm_apply_apply] at hinv
        exact congrArg Subtype.val hinv.symm
      · exact (hSfix (b p) x (fun hxT => hxU (hTU hxT))).2
    · exact (hSfix (b p) x hxT).2
  · intro x hx
    exact ⟨⟨x,hCU hx⟩,hCN hx,rfl⟩
  · intro p x
    change (S (b p)).symm x.val = p.val.val ⟨x.val,hNU x.property⟩
    rw [hSin (b p) x.val (hNU x.property)]
    have hxN : (⟨x.val,hNU x.property⟩ : U) ∈ Nsmall := by
      obtain ⟨y,hy,he⟩ := x.property
      have he' : (⟨x.val,hNU x.property⟩ : U) = y := Subtype.ext he.symm
      exact he' ▸ hy
    exact hagree (b p) (hb p) _ hxN

end EdwardsKirbyLocalAmbientExtension
