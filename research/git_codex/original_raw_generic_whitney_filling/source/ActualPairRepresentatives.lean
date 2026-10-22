import IsolatedDoublePointTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Metric
open scoped Classical
namespace Poincare4D.OriginalRawGenericWhitneyFilling
open ActualImmersionSelfPairs ActualFiniteTripleExclusion

theorem fibre_of_actual_self_pair {X : Type} (d : ℂ→X) (S : Set ℂ)
    (hn : selfTriples d S=∅) (p : ℂ × ℂ) (hp : p∈selfPairs d S)
    (z : ℂ) (hz : z∈S) (he : d z=d p.1) : z=p.1 ∨ z=p.2 := by
  have h := no_three_preimages_of_empty_selfTriples d S hn p.1 hp.1 p.2 hp.2.1
    z hz hp.2.2.2 he.symm
  rcases h with h|h|h
  · exact False.elim (hp.2.2.1 h)
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem actual_self_pair_eq_or_swap {X : Type} (d : ℂ→X) (S : Set ℂ)
    (hn : selfTriples d S=∅) (p q : ℂ × ℂ)
    (hp : p∈selfPairs d S) (hq : q∈selfPairs d S) (he : d p.1=d q.1) :
    q=p ∨ q=Prod.swap p := by
  have h₁ := fibre_of_actual_self_pair d S hn p hp q.1 hq.1 he.symm
  have h₂ := fibre_of_actual_self_pair d S hn p hp q.2 hq.2.1 (hq.2.2.2.symm.trans he.symm)
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · exact False.elim (hq.2.2.1 (h₁.trans h₂.symm))
  · exact Or.inl (Prod.ext h₁ h₂)
  · exact Or.inr (Prod.ext h₁ h₂)
  · exact False.elim (hq.2.2.1 (h₁.trans h₂.symm))

/-- Reuse the existing finite involution representative machinery. No triple
points makes the selected actual swap-orbits bijective with actual images. -/
theorem choose_actual_pair_representatives {X : Type} (d : ℂ→X) (S : Set ℂ)
    (hn : selfTriples d S=∅) (hfin : (selfPairs d S).Finite)
    (hswap : ActualPairInvolution d S) :
    ∃ (mate : selfPairs d S→selfPairs d S) (R : Set (selfPairs d S)),
      Involutive mate ∧ (∀ p, mate p≠p) ∧ (∀ p, (mate p).val=Prod.swap p.val) ∧
      R.Finite ∧ (∀ p, (p∈R ∨ mate p∈R) ∧ ¬(p∈R ∧ mate p∈R)) ∧
      Bijective (SimultaneousSphereArcs.matchingEndpoints mate R) ∧
      Injective (fun i : R=>d i.val.val.1) ∧
      range (fun i : R=>d i.val.val.1)=doublePointImages d S := by
  obtain ⟨τ,hτ,hτne,hτswap⟩ := hswap
  letI : Fintype (selfPairs d S) := hfin.fintype
  obtain ⟨R,hR,hmatch⟩ := SimultaneousSphereArcs.finite_matching_representatives τ hτ hτne
  refine ⟨τ,R,hτ,hτne,hτswap,Set.toFinite R,hR,hmatch,?_,?_⟩
  · intro i j he
    rcases actual_self_pair_eq_or_swap d S hn i.val.val j.val.val i.val.property j.val.property he
      with hj|hj
    · exact Subtype.ext (Subtype.ext hj.symm)
    · have hjτ : j.val=τ i.val := Subtype.ext (hj.trans (hτswap i.val).symm)
      exact False.elim ((hR i.val).2 ⟨i.property,hjτ ▸ j.property⟩)
  · ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val.val.1,⟨i.val.val,i.val.property,rfl⟩,rfl⟩
    · rintro ⟨x,⟨p,hp,hpx⟩,hxz⟩
      have he : d p.1=z := (congrArg d hpx).trans hxz
      let v : selfPairs d S := ⟨p,hp⟩
      rcases (hR v).1 with hr|hr
      · exact ⟨⟨v,hr⟩,he⟩
      · refine ⟨⟨τ v,hr⟩,?_⟩
        change d (τ v).val.1=z
        rw [hτswap]
        exact hp.2.2.2.symm.trans he

end Poincare4D.OriginalRawGenericWhitneyFilling
