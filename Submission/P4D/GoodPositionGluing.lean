import Submission.P4D.Port436
import Submission.P4D.RegularFamilyOperations

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Topology Function
open scoped ContinuousMap
open LashofHandleContract

namespace LashofGoodPosition

variable {P M Q U A : Type*} [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] [TopologicalSpace U] [TopologicalSpace A]

/-- The local moved family is regular on the actual total space, before any
pasting assumptions or support hypotheses are used. -/
private def movedFamily (h : RegularFamily P M U)
    (τ : U → Q) (hτ : IsLocalHomeomorph τ)
    (K : ((P × unitInterval) × U) ≃ₜ ((P × unitInterval) × U))
    (hp : ∀ z, (K z).1 = z.1) : RegularFamily (P × unitInterval) M Q :=
  postcompose
    { eval := ⟨fun z => adjustment K hp z.1 (h.eval (z.1.1,z.2)),
        (continuous_adjustment K hp).comp
          (continuous_fst.prodMk (h.eval.continuous.comp
            (continuous_fst.fst.prodMk continuous_snd)))⟩
      regular := (adjustmentTotal K hp).isLocalHomeomorph.comp
        (addParameter (T := unitInterval) h).regular }
    τ hτ

/-- Total regularity is local on an actual open spatial cover. The proof does
not assume continuity of the pasted map: it follows from the conclusion. -/
private theorem regular_of_open_cover
    (V O : TopologicalSpace.Opens M) (hcover : (V : Set M) ∪ O = univ)
    (F : A × M → Q) (fv : RegularFamily A V Q) (fo : RegularFamily A O Q)
    (hv : ∀ p (x : V), F (p,x.val) = fv.eval (p,x))
    (ho : ∀ p (x : O), F (p,x.val) = fo.eval (p,x)) :
    IsLocalHomeomorph (fun z : A × M => (z.1,F z)) := by
  let iV : A × V → A × M := fun z => (z.1,z.2.val)
  let iO : A × O → A × M := fun z => (z.1,z.2.val)
  have hiV : IsLocalHomeomorph iV :=
    ((Homeomorph.refl A).isOpenEmbedding.prodMap
      V.isOpen.isOpenEmbedding_subtypeVal).isLocalHomeomorph
  have hiO : IsLocalHomeomorph iO :=
    ((Homeomorph.refl A).isOpenEmbedding.prodMap
      O.isOpen.isOpenEmbedding_subtypeVal).isLocalHomeomorph
  have hfv : IsLocalHomeomorph ((fun z : A × M => (z.1,F z)) ∘ iV) := by
    have he : ((fun z : A × M => (z.1,F z)) ∘ iV) = fv.total := by
      funext z
      exact Prod.ext rfl (hv z.1 z.2)
    rw [he]
    exact fv.regular
  have hfo : IsLocalHomeomorph ((fun z : A × M => (z.1,F z)) ∘ iO) := by
    have he : ((fun z : A × M => (z.1,F z)) ∘ iO) = fo.total := by
      funext z
      exact Prod.ext rfl (ho z.1 z.2)
    rw [he]
    exact fo.regular
  have hvon := (hfv.isLocalHomeomorphOn (s := univ)).of_comp_right
    (hiV.isLocalHomeomorphOn (s := univ))
  have hoon := (hfo.isLocalHomeomorphOn (s := univ)).of_comp_right
    (hiO.isLocalHomeomorphOn (s := univ))
  intro z
  have hz : z.2 ∈ (V : Set M) ∪ O := by rw [hcover]; exact mem_univ _
  rcases hz with hx | hx
  · exact hvon z ⟨(z.1,⟨z.2,hx⟩),mem_univ _,rfl⟩
  · exact hoon z ⟨(z.1,⟨z.2,hx⟩),mem_univ _,rfl⟩

/-- Lashof's good-position extension formula (printed pp.315--316), on an
actual open spatial cover. Good position itself is not asserted here: the
listed actual factorization, ambient family and overlap avoidance are input.
The resulting family and its total-space regularity are constructed. -/
theorem exists_good_position_extension
    (V O : TopologicalSpace.Opens M) (hcover : (V : Set M) ∪ O = univ)
    (f : RegularFamily P M Q) (h : RegularFamily P V U)
    (τ : U → Q) (hτ : IsLocalHomeomorph τ)
    (hfactor : ∀ p (x : V), f.eval (p,x.val) = τ (h.eval (p,x)))
    (K : ((P × unitInterval) × U) ≃ₜ ((P × unitInterval) × U))
    (hp : ∀ z, (K z).1 = z.1) (D : Set U)
    (hfix : ∀ (q : P × unitInterval) x, x ∉ D → (K (q,x)).2 = x)
    (havoid : ∀ p (x : V), x.val ∈ O → h.eval (p,x) ∉ D) :
    ∃ F : RegularFamily (P × unitInterval) M Q,
      (∀ p x, F.eval ((p,0),x) = f.eval (p,x)) ∧
      (∀ q (x : V), F.eval (q,x.val) = τ (adjustment K hp q (h.eval (q.1,x)))) ∧
      (∀ q (x : O), F.eval (q,x.val) = f.eval (q.1,x.val)) ∧
      (∀ (V₁ : TopologicalSpace.Opens M) (hV₁ : V₁ ≤ V) (j : V₁ → U)
        (g : C((P × unitInterval) × V₁,Q)),
        (∀ p (x : V₁), h.eval (p,⟨x.val,hV₁ x.property⟩) =
          ParameterHomeomorph.fiber K hp (p,0) (j x)) →
        (∀ q (x : V₁), g (q,x) = τ (ParameterHomeomorph.fiber K hp q (j x))) →
        ∀ q (x : V₁), F.eval (q,x.val) = g (q,x)) := by
  classical
  let localF := movedFamily h τ hτ K hp
  have hoverlap (q : P × unitInterval) (x : V) (hx : x.val ∈ O) :
      localF.eval (q,x) = f.eval (q.1,x.val) := by
    change τ (adjustment K hp q (h.eval (q.1,x))) = _
    rw [adjustment_fixed K hp D hfix q.1 q.2 _ (havoid q.1 x hx)]
    exact (hfactor q.1 x).symm
  let value : (P × unitInterval) × M → Q := fun z =>
    if hx : z.2 ∈ V then localF.eval (z.1,⟨z.2,hx⟩) else f.eval (z.1.1,z.2)
  have hV (q) (x : V) : value (q,x.val) = localF.eval (q,x) := by
    simp only [value,dite_eq_left x.property]
  have hO (q) (x : O) : value (q,x.val) = f.eval (q.1,x.val) := by
    by_cases hx : x.val ∈ V
    · simp only [value,dite_eq_left hx]
      exact hoverlap q ⟨x.val,hx⟩ x.property
    · simp only [value,dite_eq_right hx]
  have hregular := regular_of_open_cover V O hcover value localF
    ((addParameter (T := unitInterval) f).restrict O) hV hO
  let F : RegularFamily (P × unitInterval) M Q :=
    ⟨⟨value,hregular.continuous.snd⟩,hregular⟩
  have hFV (q) (x : V) :
      F.eval (q,x.val) = τ (adjustment K hp q (h.eval (q.1,x))) := hV q x
  refine ⟨F,?_,hFV,hO,?_⟩
  · intro p x
    by_cases hx : x ∈ V
    · rw [hFV (p,0) ⟨x,hx⟩,adjustment_zero]
      exact (hfactor p ⟨x,hx⟩).symm
    · change value ((p,0),x) = _
      simp only [value,dite_eq_right hx]
  · intro V₁ hV₁ j g hj hg q x
    rw [hFV q ⟨x.val,hV₁ x.property⟩,adjustment_apply,hj q.1 x,
      Homeomorph.symm_apply_apply]
    exact (hg q x).symm

end LashofGoodPosition
