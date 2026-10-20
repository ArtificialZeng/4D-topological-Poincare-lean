import ConnellySinglePatchExtension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set Function Topology
open scoped unitInterval

namespace Poincare4D.ConnellySinglePatchExtension
open DifferentialGeometry.Topology ConnellyFiberPush ConnellyLocalAdjoinedCollar
open ConnellyExpandedRegions

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {K : Set B}
variable (e : C(B,X)) (h : C(K×I,X)) (hzero : ∀b:K,h (b,0)=e b.val)
variable (he : IsClosedEmbedding e) (hK : IsClosed K) (hh : IsClosedEmbedding h)
variable (hboundary : ∀ q : K×I,h q∈range e ↔q.2=0)
variable (a l : B→ℝ) (ca : Continuous a) (cl : Continuous l)
variable (ha : ∀b,a b∈Icc (-1:ℝ) 0) (hl : ∀b,l b∈Icc (0:ℝ) 1)

/-- The local map preserves every actual retract-marked physical subset because it
changes only the normal coordinate of the same actual H fibre. -/
theorem localRegionHomeomorph_marked_iff (E : Set X)
    (hE : ∀q:K×I,h q∈E ↔ e q.1.val∈E)
    (x : (expandedRegion e a ∩ range (adjoinedCollar e h hzero) : Set (MappingCylinder e))) :
    mappingCylinderRetract e (localRegionHomeomorph e h hzero he hK hh hboundary a l ca cl ha hl x)∈E ↔
      mappingCylinderRetract e x∈E := by
  let ea := epigraphRegionHomeomorph e h hzero he hK hh hboundary a ha
  let p := ea.symm x
  let q := signedCoordinates a ha p
  let f := epigraphHomeomorph (fun k:K=>a k.val) (fun k:K=>l k.val)
    (ca.comp continuous_subtype_val) (cl.comp continuous_subtype_val)
    (fun k=>ha k.val) (fun k=>hl k.val)
  let q' := signedCoordinates (fun b=>lowered (a b) (l b))
    (fun b=>lowered_mem _ _ (ha b) (hl b)) (f p)
  have hpa : ea p=x := ea.apply_symm_apply x
  have hrep : adjoinedCollar e h hzero q=(x:MappingCylinder e) :=
    congrArg Subtype.val hpa
  have hnew : (localRegionHomeomorph e h hzero he hK hh hboundary a l ca cl ha hl x : MappingCylinder e)=
      adjoinedCollar e h hzero q' := by
    exact (congrArg (fun y => (localRegionHomeomorph e h hzero he hK hh hboundary a l ca cl ha hl y : MappingCylinder e)) hpa.symm).trans
      (localRegionHomeomorph_epigraph e h hzero he hK hh hboundary a l ca cl ha hl p)
  change mappingCylinderRetract e
    (localRegionHomeomorph e h hzero he hK hh hboundary a l ca cl ha hl x : MappingCylinder e)∈E ↔
      mappingCylinderRetract e (x:MappingCylinder e)∈E
  rw [hnew,←hrep]
  exact (marker_adjoinedCollar e h hzero E hE q').trans
    (marker_adjoinedCollar e h hzero E hE q).symm

variable (U : Set B) (hU : IsOpen U) (hUK : U⊆K)
variable (hopen : IsOpen (h '' {q : K × I | q.1.val ∈ U ∧ (q.2 : ℝ) < 1}))
variable (hsupport : ∀b,b∉U→l b=0)

/-- The entire actual expanded-region map preserves retract-marked physical subsets. -/
theorem singlePatchHomeomorph_marked_iff (E : Set X)
    (hE : ∀q:K×I,h q∈E ↔ e q.1.val∈E) (x : expandedRegion e a) :
    mappingCylinderRetract e
      (singlePatchHomeomorph e h hzero he hK hh hboundary U hU hUK hopen a l ca cl ha hl hsupport x)∈E ↔
      mappingCylinderRetract e x∈E := by
  by_cases hx : (x:MappingCylinder e)∈range (adjoinedCollar e h hzero)
  · rw [singlePatchHomeomorph_on_region e h hzero he hK hh hboundary U hU hUK hopen a l ca cl ha hl hsupport x hx]
    exact localRegionHomeomorph_marked_iff e h hzero he hK hh hboundary a l ca cl ha hl E hE
      ⟨x,x.property,hx⟩
  · rw [singlePatchHomeomorph_outside e h hzero he hK hh hboundary U hU hUK hopen a l ca cl ha hl hsupport x hx]

/-- The original boundary graph is sent to the lowered graph over the SAME original base.
This rules out merely proving a homeomorphism with an unrelated boundary parametrization. -/
theorem singlePatchHomeomorph_graphPoint (b : B) :
    (singlePatchHomeomorph e h hzero he hK hh hboundary U hU hUK hopen a l ca cl ha hl hsupport
      ⟨graphPoint e a ha b,graphPoint_mem e a ha b⟩ : MappingCylinder e) =
      graphPoint e (fun b=>lowered (a b) (l b)) (fun b=>lowered_mem _ _ (ha b) (hl b)) b := by
  let oldGraph : expandedRegion e a := ⟨graphPoint e a ha b,graphPoint_mem e a ha b⟩
  change (singlePatchHomeomorph e h hzero he hK hh hboundary U hU hUK hopen a l ca cl ha hl hsupport oldGraph : MappingCylinder e) = _
  by_cases hb : b∈K
  · let k : K := ⟨b,hb⟩
    let p : closedFiberRegion (fun k:K=>a k.val) :=
      ⟨(k,a b),le_rfl,(ha b).2.trans (by norm_num)⟩
    let ea := epigraphRegionHomeomorph e h hzero he hK hh hboundary a ha
    let f := epigraphHomeomorph (fun k:K=>a k.val) (fun k:K=>l k.val)
      (ca.comp continuous_subtype_val) (cl.comp continuous_subtype_val)
      (fun k=>ha k.val) (fun k=>hl k.val)
    have hold : (ea p:MappingCylinder e)=graphPoint e a ha b :=
      adjoined_at_graphPoint e h hzero a ha k
    have hmem : graphPoint e a ha b∈range (adjoinedCollar e h hzero) :=
      (graphPoint_mem_range_adjoined_iff e he h hzero hboundary a ha b).mpr hb
    let x : (expandedRegion e a ∩ range (adjoinedCollar e h hzero) : Set (MappingCylinder e)) :=
      ⟨graphPoint e a ha b,graphPoint_mem e a ha b,hmem⟩
    have hpx : ea p=x := Subtype.ext hold
    have hcoord : signedCoordinates (fun b=>lowered (a b) (l b))
        (fun b=>lowered_mem _ _ (ha b) (hl b)) (f p)=
          graphSignedPoint (fun b=>lowered (a b) (l b))
            (fun b=>lowered_mem _ _ (ha b) (hl b)) k := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        exact stretch_old _ _ (ha b).2
    calc
      _ = (localRegionHomeomorph e h hzero he hK hh hboundary a l ca cl ha hl x : MappingCylinder e) :=
        singlePatchHomeomorph_on_region e h hzero he hK hh hboundary U hU hUK hopen a l ca cl ha hl hsupport oldGraph hmem
      _ = (localRegionHomeomorph e h hzero he hK hh hboundary a l ca cl ha hl (ea p) : MappingCylinder e) :=
        congrArg (fun y => (localRegionHomeomorph e h hzero he hK hh hboundary a l ca cl ha hl y : MappingCylinder e)) hpx.symm
      _ = adjoinedCollar e h hzero (signedCoordinates (fun b=>lowered (a b) (l b))
          (fun b=>lowered_mem _ _ (ha b) (hl b)) (f p)) :=
        localRegionHomeomorph_epigraph e h hzero he hK hh hboundary a l ca cl ha hl p
      _ = adjoinedCollar e h hzero (graphSignedPoint (fun b=>lowered (a b) (l b))
          (fun b=>lowered_mem _ _ (ha b) (hl b)) k) :=
        congrArg (adjoinedCollar e h hzero) hcoord
      _ = _ := adjoined_at_graphPoint e h hzero (fun b=>lowered (a b) (l b)) (fun b=>lowered_mem _ _ (ha b) (hl b)) k
  · have hmem : graphPoint e a ha b∉range (adjoinedCollar e h hzero) :=
      fun hm=>hb ((graphPoint_mem_range_adjoined_iff e he h hzero hboundary a ha b).mp hm)
    rw [singlePatchHomeomorph_outside e h hzero he hK hh hboundary U hU hUK hopen a l ca cl ha hl hsupport oldGraph hmem]
    have hz : l b=0 := hsupport b (fun h=>hb (hUK h))
    apply congrArg (mappingCylinderProduct e)
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp only [lowered_zero,hz,graphPoint]

end Poincare4D.ConnellySinglePatchExtension
