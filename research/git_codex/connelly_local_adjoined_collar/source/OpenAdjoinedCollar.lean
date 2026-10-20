import LocalAdjoinedCollar

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology

namespace Poincare4D.ConnellyLocalAdjoinedCollar
open DifferentialGeometry.Topology

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {K : Set B}

/-- The actual quotient topology, with the two existing mapping-cylinder
inclusions, detects open sets without a Hausdorff assumption. -/
theorem isOpen_mappingCylinder_of_preimages (e : C(B,X)) (S : Set (MappingCylinder e))
    (hp : IsOpen ((mappingCylinderProduct e) ⁻¹' S))
    (hx : IsOpen ((mappingCylinderOriginal e) ⁻¹' S)) : IsOpen S := by
  apply (isQuotientMap_adjunctionMk (fun b : B=>(b,(0:unitInterval))) e).isOpen_preimage.mp
  rw [isOpen_sum_iff]
  exact ⟨hp,hx⟩

theorem isOpen_product_union_original (e : C(B,X)) (he : IsEmbedding e)
    (U : Set B) (V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcompat : e ⁻¹' V=U) :
    IsOpen ((mappingCylinderProduct e) '' (U×ˢ(univ : Set unitInterval)) ∪
      (mappingCylinderOriginal e) '' V) := by
  let S := (mappingCylinderProduct e) '' (U×ˢ(univ : Set unitInterval)) ∪
    (mappingCylinderOriginal e) '' V
  have hp : (mappingCylinderProduct e) ⁻¹' S=U×ˢ(univ : Set unitInterval) := by
    ext p
    constructor
    · rintro (⟨q,hq,hqp⟩ | ⟨x,hx,hxp⟩)
      · exact (isEmbedding_mappingCylinderProduct e he).injective hqp ▸ hq
      · have hc := ((mappingCylinder_product_eq_original_iff e p x).mp hxp.symm).2
        have hb : e p.1∈V := hc ▸ hx
        exact ⟨hcompat ▸ hb,mem_univ _⟩
    · intro hp
      exact Or.inl ⟨p,hp,rfl⟩
  have hx : (mappingCylinderOriginal e) ⁻¹' S=V := by
    ext x
    constructor
    · rintro (⟨q,hq,hqx⟩ | ⟨y,hy,hyx⟩)
      · have hc := ((mappingCylinder_product_eq_original_iff e q x).mp hqx).2
        have hb : e q.1∈V := by
          change q.1∈e ⁻¹' V
          rw [hcompat]
          exact hq.1
        exact hc ▸ hb
      · exact (isEmbedding_mappingCylinderOriginal e).injective hyx ▸ hy
    · intro hx
      exact Or.inr ⟨x,hx,rfl⟩
  apply isOpen_mappingCylinder_of_preimages e S
  · rw [hp]
    exact hU.prod isOpen_univ
  · rw [hx]
    exact hV

/-- The open-patch hypothesis here is on the ORIGINAL supplied h-image.
It is not a desired openness certificate for the adjoined map. -/
theorem isOpen_adjoinedCollar_patch (e : C(B,X)) (h : C(K×unitInterval,X))
    (hzero : ∀ b : K,h (b,0)=e b.val) (he : IsEmbedding e)
    (hboundary : ∀ q : K×unitInterval,h q∈range e ↔ q.2=0)
    (U : Set B) (hU : IsOpen U) (hUK : U⊆K)
    (hopen : IsOpen (h '' {q : K×unitInterval | q.1.val∈U ∧ (q.2:ℝ)<1})) :
    IsOpen ((adjoinedCollar e h hzero) ''
      {q : K×SignedInterval | q.1.val∈U ∧ (q.2:ℝ)<1}) := by
  let V := h '' {q : K×unitInterval | q.1.val∈U ∧ (q.2:ℝ)<1}
  have hcompat : e ⁻¹' V=U := by
    ext b
    constructor
    · rintro ⟨q,hq,hqb⟩
      have ht := (hboundary q).mp ⟨b,hqb.symm⟩
      have heq : e q.1.val=e b := by
        have hz := hzero q.1
        have hq0 : q=(q.1,0) := Prod.ext rfl ht
        rw [hq0] at hqb
        exact hz.symm.trans hqb
      exact he.injective heq ▸ hq.1
    · intro hb
      refine ⟨(⟨b,hUK hb⟩,0),⟨hb,by norm_num⟩,?_⟩
      exact hzero _
  have himage : (adjoinedCollar e h hzero) ''
      {q : K×SignedInterval | q.1.val∈U ∧ (q.2:ℝ)<1} =
      (mappingCylinderProduct e) '' (U×ˢ(univ : Set unitInterval)) ∪
        (mappingCylinderOriginal e) '' V := by
    change adjoinedMap e h '' _=_
    rw [image_adjoinedMap e h hzero]
    ext w
    constructor
    · rintro (⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩)
      · exact Or.inl ⟨(q.1.val,q.2),⟨hq.1,mem_univ _⟩,rfl⟩
      · exact Or.inr ⟨h q,⟨q,⟨hq.1,hq.2⟩,rfl⟩,rfl⟩
    · rintro (⟨p,hp,rfl⟩ | ⟨x,⟨q,hq,rfl⟩,rfl⟩)
      · refine Or.inl ⟨(⟨p.1,hUK hp.1⟩,p.2),?_,rfl⟩
        exact ⟨hp.1,by change -(p.2:ℝ)<1; linarith [p.2.property.1]⟩
      · exact Or.inr ⟨q,hq,rfl⟩
  rw [himage]
  exact isOpen_product_union_original e he U V hU hopen hcompat

end Poincare4D.ConnellyLocalAdjoinedCollar
