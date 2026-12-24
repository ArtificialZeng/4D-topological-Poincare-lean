import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CompactEmbeddingFamily

noncomputable section

/-! The actual compact-image conjugation in the cylinder construction,
pasted with identity on a prescribed domain. The frontier condition is
explicit: its geometric verification for the Edwards--Kirby cylinder is
still required. No inverse extension outside the actual image is chosen. -/

noncomputable section
set_option autoImplicit false

namespace CompactEmbeddingFamily
open Set Topology
open scoped ContinuousMap

variable {P K Y : Type*} [TopologicalSpace P] [TopologicalSpace K]
  [TopologicalSpace Y] [T2Space P] [T2Space Y] [CompactSpace K]

def pastedConjugation (f : C(P × K, Y))
    (hf : ∀ p, Function.Injective (fun x => f (p, x)))
    (w : C(K, K)) (D : Set (P × Y)) (z : D) : Y := by
  classical
  exact if hz : z.val ∈ Image f then
    f (z.val.1, w (inverse f hf ⟨z.val, hz⟩))
  else z.val.2

/-- Joint continuity of conjugation pasted with identity. Only fixed points
of the actual conjugating map on the relative frontier are required. -/
theorem continuous_pastedConjugation (f : C(P × K, Y))
    (hf : ∀ p, Function.Injective (fun x => f (p, x)))
    (w : C(K, K)) (D : Set (P × Y))
    (hfront : ∀ z ∈ frontier (Subtype.val ⁻¹' Image f : Set D),
      ∀ hz : z.val ∈ Image f,
        w (inverse f hf ⟨z.val, hz⟩) = inverse f hf ⟨z.val, hz⟩) :
    Continuous (pastedConjugation f hf w D) := by
  classical
  let A : Set D := Subtype.val ⁻¹' Image f
  have hA : IsClosed A :=
    (isClosedEmbedding_total f hf).isClosed_range.preimage continuous_subtype_val
  have hc : ContinuousOn (pastedConjugation f hf w D) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    let j : C(A, Image f) :=
      ⟨fun z => ⟨z.val.val, z.property⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    have hh : Continuous (fun z : A =>
        f (z.val.val.1, w (inverse f hf (j z)))) :=
      f.continuous.comp ((continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        (w.continuous.comp ((inverse f hf).continuous.comp j.continuous)))
    apply hh.congr
    intro z
    have hz : z.val.val ∈ Image f := z.property
    change f (z.val.val.1, w (inverse f hf (j z))) = pastedConjugation f hf w D z.val
    simp only [pastedConjugation, dite_eq_left hz]
    rfl
  have hi : ContinuousOn (pastedConjugation f hf w D) (closure Aᶜ) := by
    apply (continuous_snd.comp continuous_subtype_val).continuousOn.congr
    intro z hz
    by_cases ha : z.val ∈ Image f
    · have hb : z ∈ frontier A := by
        rw [frontier_eq_closure_inter_closure]
        exact ⟨subset_closure ha, hz⟩
      simp only [pastedConjugation, dite_eq_left ha]
      rw [hfront z hb ha]
      exact apply_inverse f hf ⟨z.val, ha⟩
    · simp [pastedConjugation, ha]
  have hu : A ∪ closure Aᶜ = univ :=
    eq_univ_of_forall (fun z => by
      by_cases hz : z ∈ A
      · exact Or.inl hz
      · exact Or.inr (subset_closure hz))
  rw [← continuousOn_univ, ← hu]
  exact hc.union_of_isClosed hi hA isClosed_closure

theorem pastedConjugation_of_mem (f : C(P × K, Y))
    (hf : ∀ p, Function.Injective (fun x => f (p, x)))
    (w : C(K, K)) (D : Set (P × Y)) (z : D) (hz : z.val ∈ Image f) :
    pastedConjugation f hf w D z = f (z.val.1, w (inverse f hf ⟨z.val, hz⟩)) := by
  simp [pastedConjugation, hz]

theorem pastedConjugation_of_notMem (f : C(P × K, Y))
    (hf : ∀ p, Function.Injective (fun x => f (p, x)))
    (w : C(K, K)) (D : Set (P × Y)) (z : D) (hz : z.val ∉ Image f) :
    pastedConjugation f hf w D z = z.val.2 := by
  simp [pastedConjugation, hz]

/-- Injectivity is genuine across the seam: an inside point stays in the
same family image, while every outside point is fixed outside that image. -/
theorem injective_pastedConjugation_total (f : C(P × K, Y))
    (hf : ∀ p, Function.Injective (fun x => f (p, x)))
    (w : C(K, K)) (hw : Function.Injective w) (D : Set (P × Y)) :
    Function.Injective (fun z : D => (z.val.1, pastedConjugation f hf w D z)) := by
  classical
  intro z v h
  have hp := congrArg (fun t : P × Y => t.1) h
  change z.val.1 = v.val.1 at hp
  have hv : pastedConjugation f hf w D z = pastedConjugation f hf w D v :=
    congrArg Prod.snd h
  by_cases hz : z.val ∈ Image f <;> by_cases hh : v.val ∈ Image f
  · rw [pastedConjugation_of_mem f hf w D z hz,
      pastedConjugation_of_mem f hf w D v hh, hp] at hv
    have he := hw (hf _ hv)
    apply Subtype.ext
    apply Prod.ext hp
    rw [← apply_inverse f hf ⟨z.val, hz⟩, ← apply_inverse f hf ⟨v.val, hh⟩,
      hp, he]
  · apply False.elim
    apply hh
    refine ⟨(v.val.1, w (inverse f hf ⟨z.val, hz⟩)), ?_⟩
    apply Prod.ext
    · rfl
    rw [pastedConjugation_of_mem f hf w D z hz,
      pastedConjugation_of_notMem f hf w D v hh, hp] at hv
    exact hv
  · apply False.elim
    apply hz
    refine ⟨(z.val.1, w (inverse f hf ⟨v.val, hh⟩)), ?_⟩
    apply Prod.ext
    · rfl
    rw [pastedConjugation_of_notMem f hf w D z hz,
      pastedConjugation_of_mem f hf w D v hh, ← hp] at hv
    exact hv.symm
  · apply Subtype.ext
    apply Prod.ext hp
    simpa only [pastedConjugation, dite_eq_right hz, dite_eq_right hh] using hv

/-- Applying the pasted conjugation to an actual compact-source embedding
family gives another closed embedding family. The input is the unmodified
family, not an embedding assertion about the desired pasted output. -/
theorem isClosedEmbedding_pastedFamily_total
    {L : Type*} [TopologicalSpace L] [CompactSpace L]
    (f : C(P × K, Y)) (hf : ∀ p, Function.Injective (fun x => f (p, x)))
    (w : C(K, K)) (hw : Function.Injective w) (D : Set (P × Y))
    (hfront : ∀ z ∈ frontier (Subtype.val ⁻¹' Image f : Set D),
      ∀ hz : z.val ∈ Image f,
        w (inverse f hf ⟨z.val, hz⟩) = inverse f hf ⟨z.val, hz⟩)
    (g : C(P × L, D)) (hgbase : ∀ z, (g z).val.1 = z.1)
    (hg : ∀ p, Function.Injective (fun x => g (p, x))) :
    IsClosedEmbedding (fun z : P × L =>
      (z.1, pastedConjugation f hf w D (g z))) := by
  let c : C(P × L, Y) :=
    ⟨fun z => pastedConjugation f hf w D (g z),
      (continuous_pastedConjugation f hf w D hfront).comp g.continuous⟩
  apply isClosedEmbedding_total c
  intro p x y he
  apply hg p
  apply injective_pastedConjugation_total f hf w hw D
  apply Prod.ext
  · rw [hgbase, hgbase]
  · exact he

end CompactEmbeddingFamily
