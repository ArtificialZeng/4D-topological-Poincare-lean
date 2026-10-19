import Poincare4D.GraphPatchGeometry

/-! The actual affine move on a whole compact local graph image. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ConnellyCollaring
open Set Topology unitInterval
variable {X : Type*} [TopologicalSpace X]

def graphOnPatch (B:Set X) (U:Set B) (f:C(B,ℝ)) : C(closure U,ℝ) :=
  ⟨fun x=>f x.val,f.continuous.comp continuous_subtype_val⟩

/-- Reassociation of a bounded graph strip with the literal two-sided
collar coordinates, retaining the complete bottom and top faces. -/
def localStripCoordinates (B:Set X) (U:Set B) (f:C(B,ℝ))
    (hf:∀b,-1≤f b ∧ f b≤0) : localStrip B U f ≃ₜ graphStrip (graphOnPatch B U f) where
  toFun p:=⟨(p.val.1,(p.val.2:ℝ)),p.property,p.val.2.property.2⟩
  invFun p:=⟨(p.val.1,⟨p.val.2,(hf p.val.1.val).1.trans p.property.1,p.property.2⟩),p.property.1⟩
  left_inv p:=by apply Subtype.ext; rfl
  right_inv p:=by apply Subtype.ext; rfl
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop

/-- The local graph move is conjugate to the explicit affine fibre
homeomorphism, with no inverse-map hypothesis. -/
def localStripMove (B:Set X) (U:Set B) (f g:C(B,ℝ))
    (hf:∀b,-1≤f b ∧ f b≤0) (hg:∀b,-1≤g b ∧ g b≤0) :
    localStrip B U f ≃ₜ localStrip B U g :=
  ((localStripCoordinates B U f hf).trans
    (graphStripHomeomorph (graphOnPatch B U f) (graphOnPatch B U g)
      (fun x=>(hf x.val).2.trans_lt (by norm_num))
      (fun x=>(hg x.val).2.trans_lt (by norm_num)))).trans
    (localStripCoordinates B U g hg).symm

@[simp] theorem localStripMove_base (B:Set X) (U:Set B) (f g:C(B,ℝ))
    (hf:∀b,-1≤f b ∧ f b≤0) (hg:∀b,-1≤g b ∧ g b≤0) (p:localStrip B U f) :
    (localStripMove B U f g hf hg p).val.1=p.val.1 := rfl

@[simp] theorem localStripMove_time (B:Set X) (U:Set B) (f g:C(B,ℝ))
    (hf:∀b,-1≤f b ∧ f b≤0) (hg:∀b,-1≤g b ∧ g b≤0) (p:localStrip B U f) :
    ((localStripMove B U f g hf hg p).val.2:ℝ)=
      fibreValue (f p.val.1.val) (g p.val.1.val) p.val.2 := rfl

theorem localStripMove_same_fibre (B:Set X) (U:Set B) (f g:C(B,ℝ))
    (hf:∀b,-1≤f b ∧ f b≤0) (hg:∀b,-1≤g b ∧ g b≤0) (p:localStrip B U f)
    (he:f p.val.1.val=g p.val.1.val) :
    (localStripMove B U f g hf hg p).val=p.val := by
  apply Prod.ext (localStripMove_base B U f g hf hg p)
  apply Subtype.ext
  rw [localStripMove_time,←he,fibreValue_same ((hf p.val.1.val).2.trans_lt (by norm_num))]

theorem localStripMove_top (B:Set X) (U:Set B) (f g:C(B,ℝ))
    (hf:∀b,-1≤f b ∧ f b≤0) (hg:∀b,-1≤g b ∧ g b≤0) (p:localStrip B U f)
    (ht:(p.val.2:ℝ)=1) : (localStripMove B U f g hf hg p).val=p.val := by
  apply Prod.ext (localStripMove_base B U f g hf hg p)
  apply Subtype.ext
  rw [localStripMove_time,ht,fibreValue_top ((hf p.val.1.val).2.trans_lt (by norm_num))]

/-- Conjugation by the proved extended-patch embedding carries the
explicit fibre move to the actual entire closed image in X⁺. -/
def localImageMove (B:Set X) [T2Space X] [CompactSpace B] (U:Set B)
    (h:C(closure U×unitInterval,X)) (hz:∀x:closure U,h (x,0)=x.val.val)
    (hinj:Function.Injective h) (hB:∀p:closure U×unitInterval,h p∈B↔p.2=0)
    (f g:C(B,ℝ)) (hf:∀b,-1≤f b ∧ f b≤0) (hg:∀b,-1≤g b ∧ g b≤0) :
    localImage B U h hz f ≃ₜ localImage B U h hz g :=
  (((isClosedEmbedding_extendedPatch B U h hz hinj hB).isEmbedding.homeomorphImage
    (localStrip B U f)).symm.trans (localStripMove B U f g hf hg)).trans
      ((isClosedEmbedding_extendedPatch B U h hz hinj hB).isEmbedding.homeomorphImage
        (localStrip B U g))

theorem localImageMove_image (B:Set X) [T2Space X] [CompactSpace B] (U:Set B)
    (h:C(closure U×unitInterval,X)) (hz:∀x:closure U,h (x,0)=x.val.val)
    (hinj:Function.Injective h) (hB:∀p:closure U×unitInterval,h p∈B↔p.2=0)
    (f g:C(B,ℝ)) (hf:∀b,-1≤f b ∧ f b≤0) (hg:∀b,-1≤g b ∧ g b≤0)
    (p:localStrip B U f) :
    (localImageMove B U h hz hinj hB f g hf hg
      ⟨extendedPatch B U h hz p,⟨p.val,p.property,rfl⟩⟩:ExtensionSpace B)=
        extendedPatch B U h hz (localStripMove B U f g hf hg p) := by
  let e:localStrip B U f ≃ₜ localImage B U h hz f:=
    (isClosedEmbedding_extendedPatch B U h hz hinj hB).isEmbedding.homeomorphImage (localStrip B U f)
  change extendedPatch B U h hz (localStripMove B U f g hf hg (e.symm (e p)))=_
  rw [e.symm_apply_apply]

theorem localImageMove_symm (B:Set X) [T2Space X] [CompactSpace B] (U:Set B)
    (h:C(closure U×unitInterval,X)) (hz:∀x:closure U,h (x,0)=x.val.val)
    (hinj:Function.Injective h) (hB:∀p:closure U×unitInterval,h p∈B↔p.2=0)
    (f g:C(B,ℝ)) (hf:∀b,-1≤f b ∧ f b≤0) (hg:∀b,-1≤g b ∧ g b≤0) :
    (localImageMove B U h hz hinj hB f g hf hg).symm=
      localImageMove B U h hz hinj hB g f hg hf := by
  ext p
  rfl

/-- All points on the true closed-piece overlap are fixed, because the
only possible overlap coordinates are the zero-cutoff fibres or top. -/
theorem localImageMove_fixed (B:Set X) [T2Space X] [CompactSpace B] (U:Set B)
    (h:C(closure U×unitInterval,X)) (hz:∀x:closure U,h (x,0)=x.val.val)
    (hinj:Function.Injective h) (hB:∀p:closure U×unitInterval,h p∈B↔p.2=0)
    (f g:C(B,ℝ)) (hf:∀b,-1≤f b ∧ f b≤0) (hg:∀b,-1≤g b ∧ g b≤0)
    (hfg:∀b∉U,f b=g b) (q:localImage B U h hz f) (hq:q.val∈fixedPart B U h f) :
    (localImageMove B U h hz hinj hB f g hf hg q:ExtensionSpace B)=q.val := by
  rcases q with ⟨q,⟨p,hp,rfl⟩⟩
  rw [localImageMove_image B U h hz hinj hB f g hf hg ⟨p,hp⟩]
  rcases patch_fixedPart_overlap B U h hz hB f p hq with hb|ht
  · exact congrArg (extendedPatch B U h hz)
      (localStripMove_same_fibre B U f g hf hg ⟨p,hp⟩ (hfg p.1.val hb))
  · exact congrArg (extendedPatch B U h hz)
      (localStripMove_top B U f g hf hg ⟨p,hp⟩ ht)

end Poincare4D.ConnellyCollaring
