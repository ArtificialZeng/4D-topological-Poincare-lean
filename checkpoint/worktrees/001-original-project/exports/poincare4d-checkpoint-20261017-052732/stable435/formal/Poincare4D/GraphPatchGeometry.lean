import Poincare4D.ExtendedLocalPatch
import Poincare4D.ClosedGraphReplacement

/-! Literal closed-piece geometry of one Connelly graph push.  These
identities concern all points of X⁺ and all local-patch representatives. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ConnellyCollaring
open Set Topology unitInterval
variable {X : Type*} [TopologicalSpace X]

/-- The full part of a two-sided patch above the current lower graph. -/
def localStrip (B:Set X) (U:Set B) (f:C(B,ℝ)) : Set (PatchDomain B U) :=
  {p | f p.1.val≤(p.2:ℝ)}

def localImage (B:Set X) (U:Set B) (h:C(closure U×unitInterval,X))
    (hz:∀x:closure U,h (x,0)=x.val.val) (f:C(B,ℝ)) : Set (ExtensionSpace B) :=
  extendedPatch B U h hz '' localStrip B U f

def localInitial (B:Set X) (U:Set B) (h:C(closure U×unitInterval,X)) : Set X :=
  h '' {p | p.1.val∈U ∧ (p.2:ℝ)<1}

/-- Everything outside the interior of the old local collar together
with the added graph region over the complement of U. -/
def fixedPart (B:Set X) (U:Set B) (h:C(closure U×unitInterval,X))
    (f:C(B,ℝ)) : Set (ExtensionSpace B) :=
  old B '' (localInitial B U h)ᶜ ∪
    added B '' {p:B×NegativeTime | p.1∉U ∧ f p.1≤(p.2:ℝ)}

theorem isClosed_localStrip (B:Set X) (U:Set B) (f:C(B,ℝ)) :
    IsClosed (localStrip B U f) :=
  isClosed_le (f.continuous.comp (continuous_subtype_val.comp continuous_fst))
    (continuous_subtype_val.comp continuous_snd)

theorem isClosed_localImage (B:Set X) [T2Space X] [CompactSpace B]
    (U:Set B) (h:C(closure U×unitInterval,X))
    (hz:∀x:closure U,h (x,0)=x.val.val) (hinj:Function.Injective h)
    (hB:∀p:closure U×unitInterval,h p∈B↔p.2=0) (f:C(B,ℝ)) :
    IsClosed (localImage B U h hz f) :=
  (isClosedEmbedding_extendedPatch B U h hz hinj hB).isClosedMap _ (isClosed_localStrip B U f)

theorem isClosed_fixedPart (B:Set X) [T2Space X] [CompactSpace B]
    (U:Set B) (hU:IsOpen U) (h:C(closure U×unitInterval,X))
    (ho:IsOpen (localInitial B U h)) (f:C(B,ℝ)) :
    IsClosed (fixedPart B U h f) := by
  apply IsClosed.union
  · exact (isClosedEmbedding_old B).isClosedMap _ ho.isClosed_compl
  · apply (isClosedEmbedding_added B).isClosedMap
    exact (hU.isClosed_compl.preimage continuous_fst).inter
      (isClosed_le (f.continuous.comp continuous_fst) (continuous_subtype_val.comp continuous_snd))

theorem fixedPart_lowered_eq (B:Set X) (U:Set B)
    (h:C(closure U×unitInterval,X)) (f χ:C(B,ℝ)) (hχ:∀b∉U,χ b=0) :
    fixedPart B U h (loweredGraph f χ)=fixedPart B U h f := by
  unfold fixedPart
  congr 2
  ext p
  constructor
  · rintro ⟨hp,hf⟩
    exact ⟨hp,by simpa only [loweredGraph_eq_self f χ p.1 (hχ p.1 hp)] using hf⟩
  · rintro ⟨hp,hf⟩
    exact ⟨hp,by simpa only [loweredGraph_eq_self f χ p.1 (hχ p.1 hp)] using hf⟩

/-- The three closed pieces used by Connelly cover precisely the
complete graph region, not only a neighborhood of a boundary point. -/
theorem localImage_union_fixedPart (B:Set X) (U:Set B)
    (h:C(closure U×unitInterval,X)) (hz:∀x:closure U,h (x,0)=x.val.val)
    (f:C(B,ℝ)) (hf:∀b,-1≤f b ∧ f b≤0) :
    localImage B U h hz f ∪ fixedPart B U h f=graphRegion B f := by
  apply subset_antisymm
  · rintro q (⟨p,hp,rfl⟩ | hq)
    · rcases le_total (p.2:ℝ) 0 with ht|ht
      · rw [extendedPatch_nonpos B U h hz p ht]
        exact Or.inr ⟨(p.1.val,⟨p.2,p.2.property.1,ht⟩),hp,rfl⟩
      · rw [extendedPatch_nonneg B U h hz p ht]
        exact Or.inl ⟨_,rfl⟩
    · rcases hq with ⟨x,_,rfl⟩ | ⟨p,hp,rfl⟩
      · exact Or.inl ⟨x,rfl⟩
      · exact Or.inr ⟨p,hp.2,rfl⟩
  · rintro q (⟨x,rfl⟩ | ⟨p,hp,rfl⟩)
    · by_cases hx:x∈localInitial B U h
      · obtain ⟨p,_,hpx⟩:=hx
        apply Or.inl
        refine ⟨(p.1,⟨p.2,by linarith [p.2.property.1],p.2.property.2⟩),?_,?_⟩
        · exact (hf p.1.val).2.trans p.2.property.1
        · rw [extendedPatch_nonneg B U h hz _ p.2.property.1]
          exact congrArg (old B) hpx
      · exact Or.inr (Or.inl ⟨x,hx,rfl⟩)
    · by_cases hb:p.1∈U
      · apply Or.inl
        refine ⟨(⟨p.1,subset_closure hb⟩,
          ⟨p.2,p.2.property.1,p.2.property.2.trans (by norm_num)⟩),hp,?_⟩
        exact extendedPatch_nonpos B U h hz _ p.2.property.2
      · exact Or.inr (Or.inr ⟨p,⟨hb,hp⟩,rfl⟩)

/-- On every overlap with the unchanged part, a patch point is either
outside U or on the top face. These are exactly the affine fixed faces. -/
theorem patch_fixedPart_overlap (B:Set X) (U:Set B)
    (h:C(closure U×unitInterval,X)) (hz:∀x:closure U,h (x,0)=x.val.val)
    (hB:∀p:closure U×unitInterval,h p∈B↔p.2=0) (f:C(B,ℝ))
    (p:PatchDomain B U) (hp:extendedPatch B U h hz p∈fixedPart B U h f) :
    p.1.val∉U ∨ (p.2:ℝ)=1 := by
  by_cases hb:p.1.val∈U
  · right
    apply le_antisymm p.2.property.2
    by_contra hn
    have ht:(p.2:ℝ)<1:=lt_of_not_ge hn
    rcases hp with ⟨x,hx,he⟩ | ⟨q,hq,he⟩
    · obtain ⟨t,htt,hxt⟩:=extendedPatch_eq_old_read B U h hz p x he.symm
      exact hx ⟨(p.1,t),⟨hb,by change (t:ℝ)<1;rw [htt];exact ht⟩,hxt⟩
    · have hbq:=(extendedPatch_eq_added_read B U h hz hB p q he.symm).1
      exact hq.1 (hbq ▸ hb)
  · exact Or.inl hb

end Poincare4D.ConnellyCollaring
