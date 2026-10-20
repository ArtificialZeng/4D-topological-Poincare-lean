import ConnellyPatchLocalHomeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval

namespace Poincare4D.ConnellySinglePatchExtension
open DifferentialGeometry.Topology ConnellyFiberPush ConnellyLocalAdjoinedCollar
open ConnellyExpandedRegions ClosedRegionPairPasting

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {K : Set B}
variable (e : C(B,X)) (h : C(K×I,X)) (hzero : ∀b:K,h (b,0)=e b.val)
variable (he : IsClosedEmbedding e) (hK : IsClosed K) (hh : IsClosedEmbedding h)
variable (hboundary : ∀ q : K×I,h q∈range e ↔q.2=0)
variable (U : Set B) (hU : IsOpen U) (hUK : U⊆K)
variable (hopen : IsOpen (h '' {q : K × I | q.1.val ∈ U ∧ (q.2 : ℝ) < 1}))
variable (a l : B→ℝ) (ca : Continuous a) (cl : Continuous l)
variable (ha : ∀b,a b∈Icc (-1:ℝ) 0) (hl : ∀b,l b∈Icc (0:ℝ) 1)
variable (hsupport : ∀b,b∉U→l b=0)

include hU hUK hopen hsupport

/-- The local replacement fixes its ACTUAL ambient seam, internally from cutoff support
and the fixed top slice, rather than assuming a seam certificate. -/
theorem localRegionHomeomorph_fixes_seam
    (x : (expandedRegion e a ∩ range (adjoinedCollar e h hzero) : Set (MappingCylinder e)))
    (hx : (x:MappingCylinder e)∉interior (range (adjoinedCollar e h hzero))) :
    (localRegionHomeomorph e h hzero he hK hh hboundary a l ca cl ha hl x : MappingCylinder e)=x := by
  let ea := epigraphRegionHomeomorph e h hzero he hK hh hboundary a ha
  let p := ea.symm x
  let q := signedCoordinates a ha p
  let f := epigraphHomeomorph (fun k:K=>a k.val) (fun k:K=>l k.val)
    (ca.comp continuous_subtype_val) (cl.comp continuous_subtype_val)
    (fun k=>ha k.val) (fun k=>hl k.val)
  have hpa : ea p=x := ea.apply_symm_apply x
  have hrep : adjoinedCollar e h hzero q=(x:MappingCylinder e) :=
    congrArg Subtype.val hpa
  have hq : adjoinedCollar e h hzero q∉interior (range (adjoinedCollar e h hzero)) :=
    hrep.symm ▸ hx
  have hcoord : signedCoordinates (fun b=>lowered (a b) (l b))
      (fun b=>lowered_mem _ _ (ha b) (hl b)) (f p)=q := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact stretch_fixes_seam e h hzero he.isEmbedding hboundary U hU hUK hopen
        a l ha hsupport q hq
  calc
    (localRegionHomeomorph e h hzero he hK hh hboundary a l ca cl ha hl x : MappingCylinder e)
      = (localRegionHomeomorph e h hzero he hK hh hboundary a l ca cl ha hl (ea p) : MappingCylinder e) :=
        congrArg (fun y => (localRegionHomeomorph e h hzero he hK hh hboundary a l ca cl ha hl y : MappingCylinder e)) hpa.symm
    _ = adjoinedCollar e h hzero
        (signedCoordinates (fun b=>lowered (a b) (l b))
          (fun b=>lowered_mem _ _ (ha b) (hl b)) (f p)) :=
      localRegionHomeomorph_epigraph e h hzero he hK hh hboundary a l ca cl ha hl p
    _ = adjoinedCollar e h hzero q := congrArg (adjoinedCollar e h hzero) hcoord
    _ = x := hrep

/-- The actual single Connelly push: inside the actual closed H range use the explicit
fiber stretch; outside use the literal identity. Both gluing obligations are proved above. -/
def singlePatchHomeomorph : expandedRegion e a ≃ₜ expandedRegion e (fun b=>lowered (a b) (l b)) :=
  closedRegionPairHomeomorph
    (isClosedEmbedding_adjoinedCollar e h hzero he hK hh hboundary).isClosed_range
    (localRegionHomeomorph e h hzero he hK hh hboundary a l ca cl ha hl)
    (expandedRegions_outside_agree e h hzero he hboundary U hU hUK hopen a l ha hl hsupport)
    (localRegionHomeomorph_fixes_seam e h hzero he hK hh hboundary U hU hUK hopen a l ca cl ha hl hsupport)

theorem singlePatchHomeomorph_on_region (x : expandedRegion e a)
    (hx : (x:MappingCylinder e)∈range (adjoinedCollar e h hzero)) :
    (singlePatchHomeomorph e h hzero he hK hh hboundary U hU hUK hopen a l ca cl ha hl hsupport x : MappingCylinder e)=
      (localRegionHomeomorph e h hzero he hK hh hboundary a l ca cl ha hl
        ⟨x,x.property,hx⟩ : MappingCylinder e) :=
  closedRegionPairHomeomorph_on_region _ _ _ _ x hx

theorem singlePatchHomeomorph_outside_interior (x : expandedRegion e a)
    (hx : (x:MappingCylinder e)∉interior (range (adjoinedCollar e h hzero))) :
    (singlePatchHomeomorph e h hzero he hK hh hboundary U hU hUK hopen a l ca cl ha hl hsupport x : MappingCylinder e)=x :=
  closedRegionPairHomeomorph_outside_interior _ _ _ _ x hx

theorem singlePatchHomeomorph_outside (x : expandedRegion e a)
    (hx : (x:MappingCylinder e)∉range (adjoinedCollar e h hzero)) :
    (singlePatchHomeomorph e h hzero he hK hh hboundary U hU hUK hopen a l ca cl ha hl hsupport x : MappingCylinder e)=x :=
  singlePatchHomeomorph_outside_interior e h hzero he hK hh hboundary U hU hUK hopen
    a l ca cl ha hl hsupport x (fun hi=>hx (interior_subset hi))

end Poincare4D.ConnellySinglePatchExtension
