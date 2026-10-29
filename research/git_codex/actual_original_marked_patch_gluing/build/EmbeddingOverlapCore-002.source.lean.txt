import OriginalPatchGeometryTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalPatchGluing
open Set Function Topology
variable {A B Y : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y]
  {f : A → Y} {g : B → Y}

/-- The true inverse of an embedding, evaluated ONLY where the other patch
actually hits its range. No successful overlap inverse is an input. -/
def overlapForward (f : A → Y) (hg : IsEmbedding g) (u : f ⁻¹' range g) : g ⁻¹' range f :=
  let v := hg.toHomeomorph.symm ⟨f u.val,u.property⟩
  have hv : g v=f u.val := congrArg Subtype.val (hg.toHomeomorph.apply_symm_apply ⟨f u.val,u.property⟩)
  ⟨v,⟨u.val,hv.symm⟩⟩

omit [TopologicalSpace A] in
lemma overlapForward_image (f : A → Y) (hg : IsEmbedding g) (u : f ⁻¹' range g) :
    g (overlapForward f hg u).val=f u.val :=
  congrArg Subtype.val (hg.toHomeomorph.apply_symm_apply ⟨f u.val,u.property⟩)

def embeddingOverlapHomeomorph (hf : IsEmbedding f) (hg : IsEmbedding g) :
    (f ⁻¹' range g) ≃ₜ (g ⁻¹' range f) where
  toFun := overlapForward f hg
  invFun := overlapForward g hf
  left_inv u := Subtype.ext (hf.injective ((overlapForward_image g hf _).trans (overlapForward_image f hg u)))
  right_inv v := Subtype.ext (hg.injective ((overlapForward_image f hg _).trans (overlapForward_image g hf v)))
  continuous_toFun := (hg.toHomeomorph.symm.continuous.comp
    ((hf.continuous.comp continuous_subtype_val).subtype_mk (fun u => u.property))).subtype_mk _
  continuous_invFun := (hf.toHomeomorph.symm.continuous.comp
    ((hg.continuous.comp continuous_subtype_val).subtype_mk (fun v => v.property))).subtype_mk _

lemma embeddingOverlapHomeomorph_image (hf : IsEmbedding f) (hg : IsEmbedding g)
    (u : f ⁻¹' range g) : g (embeddingOverlapHomeomorph hf hg u).val=f u.val :=
  overlapForward_image f hg u

lemma embeddingOverlapHomeomorph_inverse_image (hf : IsEmbedding f) (hg : IsEmbedding g)
    (v : g ⁻¹' range f) : f ((embeddingOverlapHomeomorph hf hg).symm v).val=g v.val :=
  overlapForward_image g hf v

end Poincare4D.ActualOriginalPatchGluing
#print axioms Poincare4D.ActualOriginalPatchGluing.embeddingOverlapHomeomorph
