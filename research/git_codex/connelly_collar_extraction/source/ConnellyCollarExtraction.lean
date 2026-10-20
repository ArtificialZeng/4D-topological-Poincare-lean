import PositiveAddedCylinder

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology

namespace Poincare4D.ConnellyCollarExtraction
open DifferentialGeometry.Topology

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]

def zeroTime : CollarTime := ⟨0,by norm_num,by norm_num⟩

/-- Conditional extraction from a genuine homeomorphism, not a claim that
finite pushes have already constructed that homeomorphism. -/
def extractedCollar (e : C(B,X)) (G : X ≃ₜ MappingCylinder e) : C(B×CollarTime,X) where
  toFun q := G.symm (positiveProduct e q)
  continuous_toFun := G.symm.continuous.comp (positiveProduct e).continuous

@[simp] theorem extractedCollar_apply (e : C(B,X)) (G : X ≃ₜ MappingCylinder e)
    (q : B×CollarTime) :
    extractedCollar e G q=G.symm (mappingCylinderProduct e (q.1,reverseClock q.2)) := rfl

@[simp] theorem homeomorph_extractedCollar (e : C(B,X)) (G : X ≃ₜ MappingCylinder e)
    (q : B×CollarTime) : G (extractedCollar e G q)=positiveProduct e q :=
  G.apply_symm_apply _

theorem extractedCollar_zero (e : C(B,X)) (G : X ≃ₜ MappingCylinder e)
    (hgraph : ∀ b,G (e b)=mappingCylinderProduct e (b,1)) (b : B) :
    extractedCollar e G (b,zeroTime)=e b := by
  have ht : reverseClock zeroTime=1 := Subtype.ext (by norm_num [reverseClock_val,zeroTime])
  rw [extractedCollar_apply,ht,←hgraph b,G.symm_apply_apply]

theorem isOpenEmbedding_extractedCollar (e : C(B,X)) (G : X ≃ₜ MappingCylinder e)
    (he : IsEmbedding e) : IsOpenEmbedding (extractedCollar e G) :=
  G.symm.isOpenEmbedding.comp (isOpenEmbedding_positiveProduct e he)

theorem range_extractedCollar (e : C(B,X)) (G : X ≃ₜ MappingCylinder e) :
    range (extractedCollar e G)=G.symm '' (range (mappingCylinderOriginal e))ᶜ := by
  change range ((G.symm : MappingCylinder e→X) ∘ (positiveProduct e : B×CollarTime→MappingCylinder e))=_
  rw [range_comp,range_positiveProduct]

/-- The graph law also gives the genuine collar boundary preimage, rather
than just a zero-section identity. -/
theorem extractedCollar_boundary_iff (e : C(B,X)) (G : X ≃ₜ MappingCylinder e)
    (he : IsEmbedding e)
    (hgraph : ∀ b,G (e b)=mappingCylinderProduct e (b,1)) (q : B×CollarTime) :
    extractedCollar e G q∈range e ↔ (q.2:ℝ)=0 := by
  constructor
  · rintro ⟨b,hb⟩
    have hq : q=(b,zeroTime) := (isOpenEmbedding_extractedCollar e G he).injective
      (hb.symm.trans (extractedCollar_zero e G hgraph b).symm)
    exact congrArg (fun p : B×CollarTime=>(p.2:ℝ)) hq
  · intro ht
    have htime : q.2=zeroTime := Subtype.ext ht
    have hq : q=(q.1,zeroTime) := Prod.ext rfl htime
    rw [hq,extractedCollar_zero e G hgraph]
    exact ⟨q.1,rfl⟩

/-- Only an actual outside-support identity is assumed here; the resulting
entire collar range is proved to lie in that original support set. -/
theorem range_extractedCollar_subset (e : C(B,X)) (G : X ≃ₜ MappingCylinder e)
    (O : Set X) (hfix : ∀ x∉O,G x=mappingCylinderOriginal e x) :
    range (extractedCollar e G)⊆O := by
  rintro _ ⟨q,rfl⟩
  by_contra hO
  have hp : positiveProduct e q∉range (mappingCylinderOriginal e) := by
    change positiveProduct e q∈(range (mappingCylinderOriginal e))ᶜ
    rw [←range_positiveProduct e]
    exact ⟨q,rfl⟩
  exact hp ⟨extractedCollar e G q,
    (hfix _ hO).symm.trans (homeomorph_extractedCollar e G q)⟩

/-- The actual retraction-marker equivalence of the future G descends to
literal preservation of the same marker along every extracted collar fiber. -/
theorem extractedCollar_marker (e : C(B,X)) (G : X ≃ₜ MappingCylinder e)
    (E : Set X)
    (hE : ∀ x,G x∈(mappingCylinderRetract e) ⁻¹' E ↔ x∈E)
    (q : B×CollarTime) :
    extractedCollar e G q∈E ↔ e q.1∈E := by
  have hm := hE (extractedCollar e G q)
  change mappingCylinderRetract e (G (extractedCollar e G q))∈E ↔ _ at hm
  rw [homeomorph_extractedCollar] at hm
  change e q.1∈E ↔ extractedCollar e G q∈E at hm
  exact hm.symm

end Poincare4D.ConnellyCollarExtraction
