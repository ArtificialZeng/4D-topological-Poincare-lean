import Pair4Attach
import Mathlib.Topology.Maps.Proper.Basic
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
namespace Poincare4D.TriadContractR4.OnePair4
open DifferentialGeometry.Topology CompactTriadInterface TriadContractR3

section General
variable {S Y Z : Type} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
variable (i : S → Y) (a : S → Z)

theorem lower_injective (hi : Injective i) : Injective (adjunctionLower (i := i) a) := by
  intro x y h
  let f : Y ⊕ Z → Prop := Sum.elim (fun b => ∃ s, i s = b ∧ a s = x) (fun z => z = x)
  have key (s : S) : (∃ s', i s' = i s ∧ a s' = x) = (a s = x) := by
    apply propext
    constructor
    · rintro ⟨s',he,hx⟩
      simpa only [hi he] using hx
    · intro hx; exact ⟨s,rfl,hx⟩
  have hf : ∀ u v, adjunctionRel i a u v → f u = f v := by
    rintro u v ⟨s, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact key s
    · exact (key s).symm
  let g : AdjunctionSpace i a → Prop := Quot.lift f hf
  have hh := congrArg g h
  change (x = x) = (y = x) at hh
  exact (Eq.mp hh rfl).symm

theorem cell_injective (ha : Injective a) : Injective (adjunctionCell i a) := by
  intro x y h
  let f : Y ⊕ Z → Prop := Sum.elim (fun b => b = x) (fun z => ∃ s, i s = x ∧ a s = z)
  have key (s : S) : (i s = x) = (∃ s', i s' = x ∧ a s' = a s) := by
    apply propext
    constructor
    · intro hx; exact ⟨s,hx,rfl⟩
    · rintro ⟨s',hx,he⟩
      simpa only [ha he] using hx
  have hf : ∀ u v, adjunctionRel i a u v → f u = f v := by
    rintro u v ⟨s, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact key s
    · exact (key s).symm
  let g : AdjunctionSpace i a → Prop := Quot.lift f hf
  have hh := congrArg g h
  change (x = x) = (y = x) at hh
  exact (Eq.mp hh rfl).symm

theorem saturation_eq (hi : Injective i) (ha : Injective a) (C : Set (Y ⊕ Z)) :
    adjunctionMk i a ⁻¹' (adjunctionMk i a '' C) = C ∪
      Sum.inl '' (i '' (a ⁻¹' (Sum.inr ⁻¹' C))) ∪
      Sum.inr '' (a '' (i ⁻¹' (Sum.inl ⁻¹' C))) := by
  ext u
  constructor
  · rintro ⟨v,hv,he⟩
    cases u with
    | inl y =>
      cases v with
      | inl y' =>
        have h : y' = y := cell_injective i a ha he
        subst y'; exact Or.inl (Or.inl hv)
      | inr z =>
        obtain ⟨s,hs,ha'⟩ := (adjunction_cell_eq_lower_iff i a ha y z).mp he.symm
        exact Or.inl (Or.inr ⟨i s,⟨s,by change Sum.inr (a s) ∈ C; rw [ha']; exact hv,rfl⟩,by rw [hs]⟩)
    | inr z =>
      cases v with
      | inl y =>
        obtain ⟨s,hs,ha'⟩ := (adjunction_cell_eq_lower_iff i a ha y z).mp he
        exact Or.inr ⟨a s,⟨s,by change Sum.inl (i s) ∈ C; rw [hs]; exact hv,rfl⟩,by rw [ha']⟩
      | inr z' =>
        have h : z' = z := lower_injective i a hi he
        subst z'; exact Or.inl (Or.inl hv)
  · rintro ((hu | ⟨y,⟨s,hs,rfl⟩,rfl⟩) | ⟨z,⟨s,hs,rfl⟩,rfl⟩)
    · exact ⟨u,hu,rfl⟩
    · exact ⟨Sum.inr (a s),hs,(adjunction_coherence i a s).symm⟩
    · exact ⟨Sum.inl (i s),hs,adjunction_coherence i a s⟩

theorem quotient_closed (hi : IsClosedEmbedding i) (ha : IsClosedEmbedding a) :
    IsClosedMap (adjunctionMk i a) := by
  intro C hC
  apply (isQuotientMap_adjunctionMk i a).isCoinducing.isClosed_preimage.mp
  rw [saturation_eq i a hi.injective ha.injective C]
  exact (hC.union (isClosedMap_inl _ (hi.isClosedMap _
    ((hC.preimage continuous_inr).preimage ha.continuous)))).union
      (isClosedMap_inr _ (ha.isClosedMap _
        ((hC.preimage continuous_inl).preimage hi.continuous)))

theorem quotient_hausdorff [CompactSpace Y] [CompactSpace Z] [T2Space Y] [T2Space Z]
    (hi : IsClosedEmbedding i) (ha : IsClosedEmbedding a) : T2Space (AdjunctionSpace i a) := by
  let q := adjunctionMk i a
  have hqc : IsClosedMap q := quotient_closed i a hi ha
  have hq : Continuous q := continuous_adjunctionMk i a
  letI : T1Space (AdjunctionSpace i a) := ⟨by
    intro z
    induction z using Quot.inductionOn with
    | h b => simpa only [q,adjunctionMk,Set.image_singleton] using hqc {b} isClosed_singleton⟩
  have hp : IsProperMap q := isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hq,hqc,fun z => (isClosed_singleton.preimage hq).isCompact⟩
  have hd : Prod.map q q '' diagonal (Y ⊕ Z) = diagonal (AdjunctionSpace i a) := by
    ext w
    constructor
    · rintro ⟨⟨u,v⟩,hu,rfl⟩
      change u = v at hu
      exact congrArg q hu
    · intro hw
      change w.1 = w.2 at hw
      obtain ⟨u,hu⟩ := (isQuotientMap_adjunctionMk i a).surjective w.1
      exact ⟨(u,u),rfl,Prod.ext hu (hu.trans hw)⟩
  apply t2_iff_isClosed_diagonal.mpr
  rw [← hd]
  exact (hp.prodMap hp).isClosedMap _ isClosed_diagonal


end General

/-- Literal first adjunction, with the redundant single-handle label retained. -/
def footTwoInclusion (q : Fin 1 × Foot 2) : Fin 1 × Handle 2 := (q.1,q.2.val)
abbrev B := AdjunctionSpace footTwoInclusion alphaTwo

theorem footTwoInclusion_embedding : IsClosedEmbedding footTwoInclusion := by
  apply Continuous.isClosedEmbedding
  · exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  · intro q r h
    refine Prod.ext (Subsingleton.elim _ _) ?_
    exact Subtype.ext (congrArg Prod.snd h)

def oldTwo : C(A,B) := ⟨adjunctionLower alphaTwo,continuous_adjunctionLower footTwoInclusion alphaTwo⟩
def cellTwo : C(Fin 1 × Handle 2,B) :=
  ⟨adjunctionCell footTwoInclusion alphaTwo,continuous_adjunctionCell footTwoInclusion alphaTwo⟩

theorem oldTwo_injective : Injective oldTwo :=
  lower_injective footTwoInclusion alphaTwo footTwoInclusion_embedding.injective

theorem cellTwo_injective : Injective cellTwo :=
  cell_injective footTwoInclusion alphaTwo alphaTwo_injective

theorem two_seam (q : Fin 1 × Foot 2) : cellTwo (q.1,q.2.val) = oldTwo (alphaTwo q) :=
  adjunction_coherence footTwoInclusion alphaTwo q

instance : CompactSpace B := inferInstance
instance : T2Space B := quotient_hausdorff footTwoInclusion alphaTwo
  footTwoInclusion_embedding alphaTwo_embedding

theorem oldTwo_embedding : IsClosedEmbedding oldTwo :=
  oldTwo.continuous.isClosedEmbedding oldTwo_injective

theorem cellTwo_embedding : IsClosedEmbedding cellTwo :=
  cellTwo.continuous.isClosedEmbedding cellTwo_injective

end Poincare4D.TriadContractR4.OnePair4
