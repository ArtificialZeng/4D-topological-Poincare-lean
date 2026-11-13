import SBA5Transport
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.SBA5
open GlobalSelfPlumbing (Ambient)
open SmoothStageLead

section generic
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def transport (U : Opens X) (hU : Nonempty U) (f : U → Y) (hf : IsOpenEmbedding f)
    (e : OpenPartialHomeomorph X H4) : OpenPartialHomeomorph Y H4 :=
  (e.subtypeRestr hU).lift_openEmbedding hf

theorem transport_source (U : Opens X) (hU : Nonempty U) (f : U → Y) (hf : IsOpenEmbedding f)
    (e : OpenPartialHomeomorph X H4) :
    (transport U hU f hf e).source = f '' {p : U | p.val ∈ e.source} := by
  simp only [transport, OpenPartialHomeomorph.lift_openEmbedding_source, OpenPartialHomeomorph.subtypeRestr_source]
  rfl

theorem transport_apply (U : Opens X) (hU : Nonempty U) (f : U → Y) (hf : IsOpenEmbedding f)
    (e : OpenPartialHomeomorph X H4) (p : U) : transport U hU f hf e (f p) = e p.val := by
  exact OpenPartialHomeomorph.lift_openEmbedding_apply _ hf

theorem transport_compat (U : Opens X) (hU : Nonempty U) (f : U → Y) (hf : IsOpenEmbedding f)
    (e e' : OpenPartialHomeomorph X H4) (h : Compat e e') :
    Compat (transport U hU f hf e) (transport U hU f hf e') := by
  unfold Compat transport
  rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
  apply (contDiffGroupoid ∞ (𝓡∂ 4)).mem_of_eqOnSource
    (closedUnderRestriction' h (e.isOpen_inter_preimage_symm U.2))
  exact OpenPartialHomeomorph.subtypeRestr_symm_trans_subtypeRestr hU e e'
end generic

/-- The boundary leaf augmented by the literal interior block charts. -/
structure RawAtlas {n : ℕ} (sign : Fin n → Bool) where
  I : Type
  chart : I → SBase.Chart sign
  cover : ∀ p, ∃ i, p ∈ (chart i).source
  good : ∀ i, SBase.GoodChart sign (chart i)
  compat : ∀ i j, Compat (chart i) (chart j)

theorem blockPatch_compat {n : ℕ} (sign : Fin n → Bool)
    (i j : Option (FiniteKinkPorts.Label n)) :
    Compat (SBase.blockPatch sign i).half (SBase.blockPatch sign j).half := by
  obtain ⟨τ,hτ,hτeq⟩ := (ThreeStageSmoothAtlas.blockFamily sign).trans i j
  obtain ⟨τ',hτ',hτeq'⟩ := (ThreeStageSmoothAtlas.blockFamily sign).trans j i
  apply AmbientPatch.half_compat _ _ τ τ' hτ hτ'
  · intro p q h
    exact hτeq p q (Subtype.ext h)
  · intro q p h
    exact hτeq' q p (Subtype.ext h)

theorem blockPatch_good {n : ℕ} (sign : Fin n → Bool)
    (i : Option (FiniteKinkPorts.Label n)) : SBase.GoodChart sign (SBase.blockPatch sign i).half := by
  refine ⟨?_,blockPatch_compat sign i⟩
  intro x hx
  rw [AmbientPatch.half_source] at hx
  obtain ⟨p,rfl⟩ := hx
  have hp : (ThreeStageSmoothAtlas.blockMap sign i p).val ∉ FiniteKinkBoundary.boundarySet sign :=
    (ThreeStageSmoothAtlas.blockMap sign i p).property
  exact iff_of_false hp (ne_of_gt ((SBase.blockPatch sign i).half_pos _))

theorem rawAtlas_of_A1 (h : SBase.A1) {n : ℕ} (sign : Fin n → Bool) : Nonempty (RawAtlas sign) := by
  obtain ⟨I,e,hg,hc,hcover,_⟩ := h.2.2.2.2.2 n sign
  let chart : I ⊕ Option (FiniteKinkPorts.Label n) → SBase.Chart sign :=
    Sum.elim e (fun i => (SBase.blockPatch sign i).half)
  refine ⟨⟨_,chart,?_,?_,?_⟩⟩
  · intro p
    by_cases hp : p ∈ FiniteKinkBoundary.boundarySet sign
    · obtain ⟨i,hi⟩ := hcover p hp
      exact ⟨Sum.inl i,hi⟩
    · obtain ⟨i,q,hq⟩ := (ThreeStageSmoothAtlas.blockFamily sign).cover ⟨p,hp⟩
      refine ⟨Sum.inr i,?_⟩
      change p ∈ (SBase.blockPatch sign i).half.source
      rw [AmbientPatch.half_source]
      exact ⟨q,congrArg Subtype.val hq⟩
  · intro i
    cases i with
    | inl i => exact hg i
    | inr i => exact blockPatch_good sign i
  · intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hc i j
      | inr j => exact (hg i).2 j
    | inr i =>
      cases j with
      | inl j => exact ((hg j).2 i).symm
      | inr j => exact blockPatch_compat sign i j

end Poincare4D.SBA5
