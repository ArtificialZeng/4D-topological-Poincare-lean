import Poincare4D.CollarExtensionSpace
import DifferentialGeometry.Topology.ClosedCover

/-! Extending a genuine one-sided local collar into the artificially
added negative cylinder. The compact closed patch is retained in full. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ConnellyCollaring
open Set Topology unitInterval
variable {X : Type*} [TopologicalSpace X]

abbrev PatchDomain (B : Set X) (U : Set B) := closure U × Icc (-1:ℝ) 1

private def patchPieces (B : Set X) (U : Set B) (b:Bool) : Set (PatchDomain B U) :=
  if b then {p | 0≤(p.2:ℝ)} else {p | (p.2:ℝ)≤0}

private def patchBranch (B : Set X) (U : Set B)
    (h : C(closure U × unitInterval,X)) (b:Bool) :
    C(patchPieces B U b,ExtensionSpace B) := by
  cases b
  · exact ⟨fun p=>added B (p.val.1.val,⟨p.val.2,p.val.2.property.1,p.property⟩),by
      apply (added B).continuous.comp
      fun_prop⟩
  · exact ⟨fun p=>old B (h (p.val.1,⟨p.val.2,p.property,p.val.2.property.2⟩)),by
      apply (old B).continuous.comp
      apply h.continuous.comp
      fun_prop⟩

private theorem patch_cover (B : Set X) (U : Set B) : ⋃b,patchPieces B U b=univ := by
  apply eq_univ_of_forall
  intro p
  rcases le_total (p.2:ℝ) 0 with hp|hp
  · exact mem_iUnion.mpr ⟨false,hp⟩
  · exact mem_iUnion.mpr ⟨true,hp⟩

private theorem patch_closed (B : Set X) (U : Set B) (b:Bool) :
    IsClosed (patchPieces B U b) := by
  cases b
  · exact isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  · exact isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)

private theorem patch_agree (B : Set X) (U : Set B)
    (h : C(closure U × unitInterval,X)) (hz:∀x:closure U,h (x,0)=x.val.val)
    (i j:Bool) (p:PatchDomain B U) (hi:p∈patchPieces B U i) (hj:p∈patchPieces B U j) :
    patchBranch B U h i ⟨p,hi⟩=patchBranch B U h j ⟨p,hj⟩ := by
  have hzero (hp:(p.2:ℝ)≤0) (hp':0≤(p.2:ℝ)) : (p.2:ℝ)=0:=le_antisymm hp hp'
  have he (hp:(p.2:ℝ)≤0) (hp':0≤(p.2:ℝ)) :
      patchBranch B U h false ⟨p,hp⟩=patchBranch B U h true ⟨p,hp'⟩ := by
    have ht:=hzero hp hp'
    change added B (p.1.val,⟨p.2,p.2.property.1,hp⟩)=
      old B (h (p.1,⟨p.2,hp',p.2.property.2⟩))
    have ha:(⟨p.2,p.2.property.1,hp⟩:NegativeTime)=zeroTime:=Subtype.ext ht
    have hb:(⟨p.2,hp',p.2.property.2⟩:unitInterval)=0:=Subtype.ext ht
    rw [ha,hb,hz,seam]
  cases i <;> cases j
  · rfl
  · exact he hi hj
  · exact (he hj hi).symm
  · rfl

/-- The actual two-sided patch in X⁺, obtained by closed pasting from the
original local collar and the added negative cylinder. -/
def extendedPatch (B : Set X) (U : Set B) (h : C(closure U × unitInterval,X))
    (hz:∀x:closure U,h (x,0)=x.val.val) : C(PatchDomain B U,ExtensionSpace B) :=
  ContinuousMap.liftClosedCover (patchPieces B U) (patchBranch B U h)
    (patch_agree B U h hz) (patch_cover B U) (patch_closed B U) (locallyFinite_of_finite _)

theorem extendedPatch_nonpos (B : Set X) (U : Set B) (h : C(closure U × unitInterval,X))
    (hz:∀x:closure U,h (x,0)=x.val.val) (p:PatchDomain B U) (ht:(p.2:ℝ)≤0) :
    extendedPatch B U h hz p=added B (p.1.val,⟨p.2,p.2.property.1,ht⟩) :=
  ContinuousMap.liftClosedCover_coe (i:=false) ⟨p,ht⟩

theorem extendedPatch_nonneg (B : Set X) (U : Set B) (h : C(closure U × unitInterval,X))
    (hz:∀x:closure U,h (x,0)=x.val.val) (p:PatchDomain B U) (ht:0≤(p.2:ℝ)) :
    extendedPatch B U h hz p=old B (h (p.1,⟨p.2,ht,p.2.property.2⟩)) :=
  ContinuousMap.liftClosedCover_coe (i:=true) ⟨p,ht⟩

private theorem extendedPatch_cross (B : Set X) (U : Set B)
    (h : C(closure U × unitInterval,X)) (hz:∀x:closure U,h (x,0)=x.val.val)
    (hB:∀p:closure U × unitInterval,h p∈B↔p.2=0)
    (p q:PatchDomain B U) (hp:(p.2:ℝ)≤0) (hq:0≤(q.2:ℝ))
    (he:extendedPatch B U h hz p=extendedPatch B U h hz q) : p=q := by
  rw [extendedPatch_nonpos B U h hz p hp,extendedPatch_nonneg B U h hz q hq] at he
  obtain ⟨ht,he⟩:=(added_eq_old_iff B _ _).mp he
  have htR:(p.2:ℝ)=0:=congrArg Subtype.val ht
  have hqB:h (q.1,⟨q.2,hq,q.2.property.2⟩)∈B := he ▸ p.1.val.property
  have hqt: (⟨q.2,hq,q.2.property.2⟩:unitInterval)=0:=(hB _).mp hqB
  have hqtR:(q.2:ℝ)=0:=congrArg Subtype.val hqt
  rw [hqt,hz] at he
  apply Prod.ext
  · exact Subtype.ext (Subtype.ext he)
  · exact Subtype.ext (htR.trans hqtR.symm)

theorem injective_extendedPatch (B : Set X) (U : Set B)
    (h : C(closure U × unitInterval,X)) (hz:∀x:closure U,h (x,0)=x.val.val)
    (hinj:Function.Injective h) (hB:∀p:closure U × unitInterval,h p∈B↔p.2=0) :
    Function.Injective (extendedPatch B U h hz) := by
  intro p q he
  rcases le_total (p.2:ℝ) 0 with hp|hp
  · rcases le_total (q.2:ℝ) 0 with hq|hq
    · rw [extendedPatch_nonpos B U h hz p hp,extendedPatch_nonpos B U h hz q hq] at he
      have he':=(added_injective B) he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he'))
        (Subtype.ext (congrArg (fun z:B×NegativeTime=>(z.2:ℝ)) he'))
    · exact extendedPatch_cross B U h hz hB p q hp hq he
  · rcases le_total (q.2:ℝ) 0 with hq|hq
    · exact (extendedPatch_cross B U h hz hB q p hq hp he.symm).symm
    · rw [extendedPatch_nonneg B U h hz p hp,extendedPatch_nonneg B U h hz q hq] at he
      have he':=hinj ((old_injective B) he)
      have hfirst:p.1=q.1:=congrArg (fun z:closure U×unitInterval=>z.1) he'
      exact Prod.ext hfirst
        (Subtype.ext (congrArg (fun z:closure U×unitInterval=>(z.2:ℝ)) he'))

theorem isClosedEmbedding_extendedPatch (B : Set X) [T2Space X] [CompactSpace B]
    (U : Set B) (h : C(closure U × unitInterval,X))
    (hz:∀x:closure U,h (x,0)=x.val.val)
    (hinj:Function.Injective h) (hB:∀p:closure U × unitInterval,h p∈B↔p.2=0) :
    IsClosedEmbedding (extendedPatch B U h hz) := by
  let:CompactSpace (closure U):=isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  exact (extendedPatch B U h hz).continuous.isClosedEmbedding (injective_extendedPatch B U h hz hinj hB)

end Poincare4D.ConnellyCollaring

namespace Poincare4D.ConnellyCollaring
open Set Topology unitInterval
variable {X : Type*} [TopologicalSpace X]

theorem extendedPatch_eq_added_read (B : Set X) (U : Set B)
    (h : C(closure U × unitInterval,X)) (hz:∀x:closure U,h (x,0)=x.val.val)
    (hB:∀p:closure U × unitInterval,h p∈B↔p.2=0)
    (p:PatchDomain B U) (q:B×NegativeTime)
    (he:extendedPatch B U h hz p=added B q) :
    p.1.val=q.1 ∧ (p.2:ℝ)=(q.2:ℝ) := by
  rcases le_total (p.2:ℝ) 0 with hp|hp
  · rw [extendedPatch_nonpos B U h hz p hp] at he
    have he':=added_injective B he
    exact ⟨congrArg Prod.fst he',congrArg (fun z:B×NegativeTime=>(z.2:ℝ)) he'⟩
  · rw [extendedPatch_nonneg B U h hz p hp] at he
    obtain ⟨hqt,hqx⟩:=(added_eq_old_iff B q _).mp he.symm
    have hmem:h (p.1,⟨p.2,hp,p.2.property.2⟩)∈B:=hqx ▸ q.1.property
    have hpt:(⟨p.2,hp,p.2.property.2⟩:unitInterval)=0:=(hB _).mp hmem
    have hptR:(p.2:ℝ)=0:=congrArg Subtype.val hpt
    rw [hpt,hz] at hqx
    exact ⟨(Subtype.ext hqx).symm,hptR.trans (congrArg Subtype.val hqt).symm⟩

theorem extendedPatch_eq_old_read (B : Set X) (U : Set B)
    (h : C(closure U × unitInterval,X)) (hz:∀x:closure U,h (x,0)=x.val.val)
    (p:PatchDomain B U) (x:X) (he:extendedPatch B U h hz p=old B x) :
    ∃t:unitInterval,(t:ℝ)=(p.2:ℝ) ∧ h (p.1,t)=x := by
  rcases le_total (p.2:ℝ) 0 with hp|hp
  · rw [extendedPatch_nonpos B U h hz p hp] at he
    obtain ⟨hpt,hpx⟩:=(added_eq_old_iff B _ x).mp he
    refine ⟨0,(congrArg Subtype.val hpt).symm,?_⟩
    exact (hz p.1).trans hpx
  · rw [extendedPatch_nonneg B U h hz p hp] at he
    exact ⟨⟨p.2,hp,p.2.property.2⟩,rfl,old_injective B he⟩

end Poincare4D.ConnellyCollaring
