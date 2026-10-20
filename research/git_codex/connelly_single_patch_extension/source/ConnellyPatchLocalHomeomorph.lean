import ConnellyPatchSeam
import ConnellyAdjoinedRegions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval

namespace Poincare4D.ConnellySinglePatchExtension
open DifferentialGeometry.Topology ConnellyFiberPush ConnellyLocalAdjoinedCollar
open ConnellyExpandedRegions

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {K : Set B}
variable (e : C(B,X)) (h : C(K×I,X)) (hzero : ∀b:K,h (b,0)=e b.val)
variable (he : IsClosedEmbedding e) (hK : IsClosed K) (hh : IsClosedEmbedding h)
variable (hboundary : ∀ q : K×I,h q∈range e ↔ q.2=0)

include he

/-- The exact range of the actual epigraph map, supplied by the actual H-region inequality. -/
theorem epigraphMap_range (a : B→ℝ) (ha : ∀b,a b∈Icc (-1:ℝ) 0) :
    range (epigraphMap e h hzero a ha) =
      expandedRegion e a ∩ range (adjoinedCollar e h hzero) := by
  ext w
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨(adjoined_mem_expandedRegion_iff e he h hzero a ha _).mpr p.property.1,
      ⟨signedCoordinates a ha p,rfl⟩⟩
  · rintro ⟨hw,⟨q,hqw⟩⟩
    have hqa : a q.1.val≤(q.2:ℝ) :=
      (adjoined_mem_expandedRegion_iff e he h hzero a ha q).mp (hqw.symm ▸ hw)
    let p : closedFiberRegion (fun k:K=>a k.val) :=
      ⟨(q.1,(q.2:ℝ)),hqa,q.2.property.2⟩
    refine ⟨p,?_⟩
    have hq : signedCoordinates a ha p=q := Prod.ext rfl (Subtype.ext rfl)
    exact (congrArg (adjoinedCollar e h hzero) hq).trans hqw

/-- No local replacement equivalence is assumed: this is the real H-coordinate embedding
restricted to its independently computed range. -/
def epigraphRegionHomeomorph (a : B→ℝ) (ha : ∀b,a b∈Icc (-1:ℝ) 0) :
    closedFiberRegion (fun k:K=>a k.val) ≃ₜ
      (expandedRegion e a ∩ range (adjoinedCollar e h hzero) : Set (MappingCylinder e)) :=
  (epigraphMap_isEmbedding e h hzero he hK hh hboundary a ha).toHomeomorph.trans
    (Homeomorph.setCongr (epigraphMap_range e h hzero he a ha))

@[simp] theorem epigraphRegionHomeomorph_apply (a : B→ℝ)
    (ha : ∀b,a b∈Icc (-1:ℝ) 0) (p : closedFiberRegion (fun k:K=>a k.val)) :
    (epigraphRegionHomeomorph e h hzero he hK hh hboundary a ha p : MappingCylinder e) =
      adjoinedCollar e h hzero (signedCoordinates a ha p) := rfl

def localRegionHomeomorph (a l : B→ℝ) (ca : Continuous a) (cl : Continuous l)
    (ha : ∀b,a b∈Icc (-1:ℝ) 0) (hl : ∀b,l b∈Icc (0:ℝ) 1) :
    (expandedRegion e a ∩ range (adjoinedCollar e h hzero) : Set (MappingCylinder e)) ≃ₜ
      (expandedRegion e (fun b=>lowered (a b) (l b)) ∩
        range (adjoinedCollar e h hzero) : Set (MappingCylinder e)) :=
  (epigraphRegionHomeomorph e h hzero he hK hh hboundary a ha).symm.trans
    ((epigraphHomeomorph (fun k:K=>a k.val) (fun k:K=>l k.val)
      (ca.comp continuous_subtype_val) (cl.comp continuous_subtype_val)
      (fun k=>ha k.val) (fun k=>hl k.val)).trans
      (epigraphRegionHomeomorph e h hzero he hK hh hboundary
        (fun b=>lowered (a b) (l b)) (fun b=>lowered_mem _ _ (ha b) (hl b))))

theorem localRegionHomeomorph_epigraph (a l : B→ℝ) (ca : Continuous a) (cl : Continuous l)
    (ha : ∀b,a b∈Icc (-1:ℝ) 0) (hl : ∀b,l b∈Icc (0:ℝ) 1)
    (p : closedFiberRegion (fun k:K=>a k.val)) :
    (localRegionHomeomorph e h hzero he hK hh hboundary a l ca cl ha hl
      (epigraphRegionHomeomorph e h hzero he hK hh hboundary a ha p) : MappingCylinder e) =
      adjoinedCollar e h hzero (signedCoordinates (fun b=>lowered (a b) (l b))
        (fun b=>lowered_mem _ _ (ha b) (hl b))
        (epigraphHomeomorph (fun k:K=>a k.val) (fun k:K=>l k.val)
          (ca.comp continuous_subtype_val) (cl.comp continuous_subtype_val)
          (fun k=>ha k.val) (fun k=>hl k.val) p)) := by
  change (epigraphRegionHomeomorph e h hzero he hK hh hboundary
    (fun b=>lowered (a b) (l b)) (fun b=>lowered_mem _ _ (ha b) (hl b))
    ((epigraphHomeomorph (fun k:K=>a k.val) (fun k:K=>l k.val)
      (ca.comp continuous_subtype_val) (cl.comp continuous_subtype_val)
      (fun k=>ha k.val) (fun k=>hl k.val))
      ((epigraphRegionHomeomorph e h hzero he hK hh hboundary a ha).symm
        ((epigraphRegionHomeomorph e h hzero he hK hh hboundary a ha) p))) : MappingCylinder e) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

end Poincare4D.ConnellySinglePatchExtension
