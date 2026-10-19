import HalfSpaceProduct

/-! Actual restriction of a half-space chart to an identified physical
boundary. No charted-space structure on that boundary is an input. -/
noncomputable section

namespace Poincare4D.HalfSpaceBoundaryRestriction
open Set Topology
open HalfSpaceCollar (H4 E3 halfProduct)

/-- The actual zero hyperplane, with its inherited topology. -/
def zeroPlane : Set H4 := {q | q.val 0 = 0}

def zeroInsert (u : E3) : H4 := halfProduct (0, u)
def zeroProject (q : H4) : E3 := (halfProduct.symm q).2

@[simp] theorem zeroInsert_normal (u : E3) : (zeroInsert u).val 0 = 0 := rfl
@[simp] theorem zeroInsert_tangent (u : E3) (j : Fin 3) :
    (zeroInsert u).val j.succ = u j := rfl
@[simp] theorem zeroProject_insert (u : E3) : zeroProject (zeroInsert u) = u := rfl

theorem zeroInsert_project (q : H4) (hq : q.val 0 = 0) :
    zeroInsert (zeroProject q) = q := by
  apply Subtype.ext
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact hq.symm
  · rfl

theorem continuous_zeroInsert : Continuous zeroInsert :=
  halfProduct.continuous.comp (continuous_const.prodMk continuous_id)

theorem continuous_zeroProject : Continuous zeroProject :=
  continuous_snd.comp halfProduct.symm.continuous

/-- Explicit zero-plane homeomorphism: discard coordinate zero, with
inverse inserting zero before the three unchanged coordinates. -/
def zeroPlaneHomeomorph : zeroPlane ≃ₜ E3 where
  toFun q := zeroProject q.val
  invFun u := ⟨zeroInsert u, zeroInsert_normal u⟩
  left_inv q := Subtype.ext (zeroInsert_project q.val q.property)
  right_inv := zeroProject_insert
  continuous_toFun := continuous_zeroProject.comp continuous_subtype_val
  continuous_invFun := continuous_zeroInsert.subtype_mk _

variable {X : Type*} [TopologicalSpace X]

def sourceBoundary (e : OpenPartialHomeomorph X H4) (B : Set X) : Set B :=
  Subtype.val ⁻¹' e.source

def targetBoundary (e : OpenPartialHomeomorph X H4) : Set E3 :=
  zeroInsert ⁻¹' e.target

theorem isOpen_sourceBoundary (e : OpenPartialHomeomorph X H4) (B : Set X) :
    IsOpen (sourceBoundary e B) := e.open_source.preimage continuous_subtype_val

theorem isOpen_targetBoundary (e : OpenPartialHomeomorph X H4) :
    IsOpen (targetBoundary e) := e.open_target.preimage continuous_zeroInsert

/-- The actual pointwise compatibility required to restrict a chart. -/
def Compatible (e : OpenPartialHomeomorph X H4) (B : Set X) : Prop :=
  ∀ x ∈ e.source, (e x).val 0 = 0 ↔ x ∈ B

/-- Homeomorphism between the genuine boundary source and the genuine
open zero-plane target, proved from the actual chart inverse. -/
def restrictionHomeomorph (e : OpenPartialHomeomorph X H4) (B : Set X)
    (hB : Compatible e B) : sourceBoundary e B ≃ₜ targetBoundary e where
  toFun x := ⟨zeroProject (e x.val.val), by
    change zeroInsert (zeroProject (e x.val.val)) ∈ e.target
    rw [zeroInsert_project _ ((hB x.val.val x.property).mpr x.val.property)]
    exact e.map_source x.property⟩
  invFun u := ⟨⟨e.symm (zeroInsert u.val), by
    apply (hB _ (e.map_target u.property)).mp
    rw [e.right_inv u.property]
    exact zeroInsert_normal u.val⟩, e.map_target u.property⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change e.symm (zeroInsert (zeroProject (e x.val.val))) = x.val.val
    rw [zeroInsert_project _ ((hB x.val.val x.property).mpr x.val.property)]
    exact e.left_inv x.property
  right_inv u := by
    apply Subtype.ext
    change zeroProject (e (e.symm (zeroInsert u.val))) = u.val
    rw [e.right_inv u.property, zeroProject_insert]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_zeroProject.comp
    exact e.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun x => x.property)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact e.symm.continuousOn.comp_continuous
      (continuous_zeroInsert.comp continuous_subtype_val) (fun u => u.property)

def sourceCoordinates (e : OpenPartialHomeomorph X H4) (B : Set X)
    (hB : Compatible e B) : sourceBoundary e B → E3 :=
  Subtype.val ∘ restrictionHomeomorph e B hB

theorem isOpenEmbedding_sourceCoordinates (e : OpenPartialHomeomorph X H4) (B : Set X)
    (hB : Compatible e B) : IsOpenEmbedding (sourceCoordinates e B hB) :=
  (isOpen_targetBoundary e).isOpenEmbedding_subtypeVal.comp
    (restrictionHomeomorph e B hB).isOpenEmbedding

def sourceCoordinateChart (e : OpenPartialHomeomorph X H4) (B : Set X)
    (hB : Compatible e B) (hne : Nonempty (sourceBoundary e B)) :
    OpenPartialHomeomorph (sourceBoundary e B) E3 := by
  letI := hne
  exact (isOpenEmbedding_sourceCoordinates e B hB).toOpenPartialHomeomorph (sourceCoordinates e B hB)

theorem sourceCoordinateChart_source (e : OpenPartialHomeomorph X H4) (B : Set X)
    (hB : Compatible e B) (hne : Nonempty (sourceBoundary e B)) :
    (sourceCoordinateChart e B hB hne).source = univ := by
  let := hne
  exact (isOpenEmbedding_sourceCoordinates e B hB).toOpenPartialHomeomorph_source
    (sourceCoordinates e B hB)

/-- An actual E3 chart on the physical boundary, with no prior boundary
atlas assumption. Nonemptiness is just a point in this chart's boundary source. -/
def boundaryChart (e : OpenPartialHomeomorph X H4) (B : Set X)
    (hB : Compatible e B) (hne : Nonempty (sourceBoundary e B)) :
    OpenPartialHomeomorph B E3 :=
  (sourceCoordinateChart e B hB hne).lift_openEmbedding
    (isOpen_sourceBoundary e B).isOpenEmbedding_subtypeVal

theorem boundaryChart_source (e : OpenPartialHomeomorph X H4) (B : Set X)
    (hB : Compatible e B) (hne : Nonempty (sourceBoundary e B)) :
    (boundaryChart e B hB hne).source = Subtype.val ⁻¹' e.source := by
  rw [boundaryChart, OpenPartialHomeomorph.lift_openEmbedding_source,
    sourceCoordinateChart_source, image_univ, Subtype.range_coe]
  rfl

theorem boundaryChart_apply (e : OpenPartialHomeomorph X H4) (B : Set X)
    (hB : Compatible e B) (hne : Nonempty (sourceBoundary e B))
    (x : B) (hx : x.val ∈ e.source) :
    boundaryChart e B hB hne x = zeroProject (e x.val) := by
  have h := OpenPartialHomeomorph.lift_openEmbedding_apply
    (sourceCoordinateChart e B hB hne) (isOpen_sourceBoundary e B).isOpenEmbedding_subtypeVal
    (x := ⟨x, hx⟩)
  exact h

theorem boundaryChart_target (e : OpenPartialHomeomorph X H4) (B : Set X)
    (hB : Compatible e B) (hne : Nonempty (sourceBoundary e B)) :
    (boundaryChart e B hB hne).target = targetBoundary e := by
  rw [boundaryChart, OpenPartialHomeomorph.lift_openEmbedding_target, sourceCoordinateChart,
    IsOpenEmbedding.toOpenPartialHomeomorph_target]
  change range ((Subtype.val : targetBoundary e → E3) ∘ restrictionHomeomorph e B hB) = _
  rw [range_comp, (restrictionHomeomorph e B hB).range_coe, image_univ, Subtype.range_coe]

end Poincare4D.HalfSpaceBoundaryRestriction

#print axioms Poincare4D.HalfSpaceBoundaryRestriction.zeroPlane
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.zeroInsert
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.zeroProject
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.zeroInsert_normal
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.zeroInsert_tangent
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.zeroProject_insert
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.zeroInsert_project
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.continuous_zeroInsert
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.continuous_zeroProject
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.zeroPlaneHomeomorph
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.sourceBoundary
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.targetBoundary
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.isOpen_sourceBoundary
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.isOpen_targetBoundary
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.Compatible
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.restrictionHomeomorph
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.sourceCoordinates
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.isOpenEmbedding_sourceCoordinates
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.sourceCoordinateChart
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.sourceCoordinateChart_source
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.boundaryChart
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.boundaryChart_source
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.boundaryChart_apply
#print axioms Poincare4D.HalfSpaceBoundaryRestriction.boundaryChart_target
