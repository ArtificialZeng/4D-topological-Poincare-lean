import Submission.P4D.Port436
import Submission.P4D.AmbientHomeomorphRestriction
import Submission.P4D.LocalAmbientExtension

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Metric Topology Function
open scoped ContinuousMap
open EdwardsKirbyUniformHandle EdwardsKirbyFiniteGluing

namespace EdwardsKirbyLocalAmbientExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [LocallyCompactSpace E]

/-- The actual local ambient extension restricts to every open Euclidean
ambient environment containing its source.  The two-sided preservation is
proved from the original compact support, rather than supplied as input. -/
theorem exists_local_ambient_extension_in_open
    (h4 : Module.finrank ℝ E = 4)
    (Ω U V : TopologicalSpace.Opens E) (hUΩ : U ≤ Ω) (C D : Set E)
    (hC : IsCompact C) (hCU : C ⊆ U) (hD : IsClosed D) (hDV : D ⊆ V) :
    ∃ T : Set E, IsCompact T ∧ T ⊆ U ∧
      IsCompact ((Subtype.val : Ω → E) ⁻¹' T) ∧
      ∃ P : TopologicalSpace.Opens (OriginalEmbeddings U V),
        ∃ hi : originalInclusion U V ∈ P,
          ∃ G : (P × Ω) ≃ₜ (P × Ω),
            (∀ z, (G z).1 = z.1) ∧
            (∀ x, (G (⟨originalInclusion U V,hi⟩,x)).2 = x) ∧
            (∀ p (x : Ω), x.val ∈ D ∨ x.val ∉ T →
              (G (p,x)).2 = x ∧ (G.symm (p,x)).2 = x) ∧
            ∃ N : TopologicalSpace.Opens E,
              C ⊆ N ∧ ∃ hNU : (N : Set E) ⊆ U,
                ∀ (p : P) (x : N),
                  ((G (p,⟨x.val,hUΩ (hNU x.property)⟩)).2 : E) =
                    p.val.val ⟨x.val,hNU x.property⟩ := by
  obtain ⟨T,hT,hTU,P,hi,G,hparam,hbase,hfix,N,hCN,hNU,hagree⟩ :=
    exists_local_ambient_extension h4 U V C D hC hCU hD hDV
  have hTΩ : T ⊆ Ω := fun _ hx => hUΩ (hTU hx)
  have hcompact : IsCompact ((Subtype.val : Ω → E) ⁻¹' T) :=
    Ω.isOpenEmbedding'.isEmbedding.isInducing.isCompact_preimage' hT
      (fun x hx => ⟨⟨x,hTΩ hx⟩,rfl⟩)
  have hfixT : ∀ p x, x ∉ T → (G (p,x)).2 = x :=
    fun p x hx => hfix p x (Or.inr hx)
  let H := AmbientHomeomorphRestriction.restrictFamily G hparam hfixT hTΩ
  have hHp : ∀ z, (H z).1 = z.1 :=
    (AmbientHomeomorphRestriction.restrictFamily_properties G hparam hfixT hTΩ).1
  refine ⟨T,hT,hTU,hcompact,P,hi,H,hHp,?_,?_,N,hCN,hNU,?_⟩
  · intro x
    exact Subtype.ext (hbase x.val)
  · intro p x hx
    have he : (H (p,x)).2 = x := Subtype.ext (hfix p x.val hx)
    have he' : H (p,x) = (p,x) := Prod.ext (hHp _) he
    have hi' : H.symm (p,x) = (p,x) := by
      have hv := congrArg H.symm he'
      simpa only [H.symm_apply_apply] using hv.symm
    exact ⟨he,congrArg Prod.snd hi'⟩
  · intro p x
    exact hagree p x

end EdwardsKirbyLocalAmbientExtension
