import AdjunctionProduct
import CornerHalfSpace

/-! The actual four-dimensional adjunction edge model and its physical
unattached boundary. This proves an explicit model homeomorphism; identification
of an actual finite plumbing attachment with these local models is separate. -/

noncomputable section

open scoped Manifold

namespace Poincare4D.AttachmentEdgeAtlas

open Set Metric Topology DifferentialGeometry.Topology PlumbingCorner AttachmentManifoldRoute

abbrev Model := EuclideanHalfSpace 4
abbrev ChildFour := Quadrant × (ℝ × ℝ)
abbrev ParentFour := HalfPlane × (ℝ × ℝ)

def childInclusionFour : ChildFour → EdgeFour :=
  adjunctionCell (Prod.map childRay id) (Prod.map parentRay id)

def parentInclusionFour : ParentFour → EdgeFour :=
  adjunctionLower (i := Prod.map childRay id) (Prod.map parentRay id)

/-- This is the actual product-piece adjunction, not an assumed interchange
of a quotient with the two unchanged tangential coordinates. -/
def edgeModel : EdgeFour ≃ₜ Model := edgeFourHomeomorph.trans CompactAtlasModels.cornerModel

def normal (x : EdgeFour) : ℝ := (edgeModel x).val 0

theorem normal_child (p : ChildFour) : normal (childInclusionFour p) = Real.sqrt p.1.val.1 := rfl

theorem normal_parent (p : ParentFour) :
    normal (parentInclusionFour p) = (squareRoot p.1).val.1 := rfl

theorem childModel_normal_zero_iff (p : Quadrant) :
    (childModel p).val.2 = 0 ↔ p.val.1 = 0 := by
  exact Real.sqrt_eq_zero p.property.1

/-- The attached positive parent ray becomes interior; only the nonpositive
part of the original parent boundary remains as physical boundary. -/
theorem parentModel_normal_zero_iff (p : HalfPlane) :
    (parentModel p).val.2 = 0 ↔ p.val.1 ≤ 0 ∧ p.val.2 = 0 := by
  have he := squareMap_squareRoot p
  have hf := congrArg (fun q : HalfPlane => q.val.1) he
  have hs := congrArg (fun q : HalfPlane => q.val.2) he
  change (squareRoot p).val.1 = 0 ↔ _
  constructor
  · intro hz
    change (squareRoot p).val.1 ^ 2 - (squareRoot p).val.2 ^ 2 = p.val.1 at hf
    change 2 * (squareRoot p).val.1 * (squareRoot p).val.2 = p.val.2 at hs
    rw [hz] at hf hs
    constructor
    · nlinarith [sq_nonneg (squareRoot p).val.2]
    · simpa using hs.symm
  · rintro ⟨hx, hy⟩
    have hr : radius p.val = -p.val.1 := by
      simp [radius, hy, Real.sqrt_sq_eq_abs, abs_of_nonpos hx]
    change Real.sqrt ((radius p.val + p.val.1) / 2) = 0
    rw [hr]
    simp

def childBoundary : Set ChildFour := {p | p.1.val.1 = 0}
def parentBoundary : Set ParentFour := {p | p.1.val.1 ≤ 0 ∧ p.1.val.2 = 0}

/-- The two actual unglued physical faces in the actual adjunction. -/
def edgeBoundary : Set EdgeFour :=
  childInclusionFour '' childBoundary ∪ parentInclusionFour '' parentBoundary

theorem normal_child_zero_iff (p : ChildFour) :
    normal (childInclusionFour p) = 0 ↔ p ∈ childBoundary :=
  childModel_normal_zero_iff p.1

theorem normal_parent_zero_iff (p : ParentFour) :
    normal (parentInclusionFour p) = 0 ↔ p ∈ parentBoundary :=
  parentModel_normal_zero_iff p.1

/-- Normal zero detects precisely the actual unglued faces, including their
common edge, and excludes the positive glued ray. -/
theorem normal_zero_iff (x : EdgeFour) : normal x = 0 ↔ x ∈ edgeBoundary := by
  constructor
  · intro hz
    induction x using Quot.ind with
    | mk p =>
      cases p with
      | inl p =>
        exact Or.inl ⟨p, (normal_child_zero_iff p).mp hz, rfl⟩
      | inr p =>
        exact Or.inr ⟨p, (normal_parent_zero_iff p).mp hz, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact (normal_child_zero_iff p).mpr hp
    · exact (normal_parent_zero_iff p).mpr hp

theorem positive_seam_normal (s : Ray) (hs : 0 < (s : ℝ)) (t : ℝ × ℝ) :
    0 < normal (childInclusionFour (childRay s, t)) := Real.sqrt_pos.mpr hs

theorem positive_seam_not_boundary (s : Ray) (hs : 0 < (s : ℝ)) (t : ℝ × ℝ) :
    childInclusionFour (childRay s, t) ∉ edgeBoundary := by
  intro hb
  have hz := (normal_zero_iff _).mpr hb
  have hp := positive_seam_normal s hs t
  linarith

@[instance_reducible]
def chartedSpace : ChartedSpace Model EdgeFour where
  atlas := {edgeModel.toOpenPartialHomeomorph}
  chartAt _ := edgeModel.toOpenPartialHomeomorph
  mem_chart_source _ := by trivial
  chart_mem_atlas _ := rfl

theorem isBoundaryPoint_iff (x : EdgeFour) :
    letI := chartedSpace
    (𝓡∂ 4).IsBoundaryPoint x ↔ x ∈ edgeBoundary := by
  let : ChartedSpace Model EdgeFour := chartedSpace
  change (edgeModel x).val ∈ frontier (range (𝓡∂ 4)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = normal x ↔ _
  simpa only [eq_comm] using normal_zero_iff x

theorem manifoldBoundary_eq :
    letI := chartedSpace
    (𝓡∂ 4).boundary EdgeFour = edgeBoundary := by
  let : ChartedSpace Model EdgeFour := chartedSpace
  ext x
  exact isBoundaryPoint_iff x

theorem isManifold_zero :
    letI := chartedSpace
    IsManifold (𝓡∂ 4) 0 EdgeFour := by
  infer_instance

end Poincare4D.AttachmentEdgeAtlas

#print axioms Poincare4D.AttachmentEdgeAtlas.Model
#print axioms Poincare4D.AttachmentEdgeAtlas.ChildFour
#print axioms Poincare4D.AttachmentEdgeAtlas.ParentFour
#print axioms Poincare4D.AttachmentEdgeAtlas.childInclusionFour
#print axioms Poincare4D.AttachmentEdgeAtlas.parentInclusionFour
#print axioms Poincare4D.AttachmentEdgeAtlas.edgeModel
#print axioms Poincare4D.AttachmentEdgeAtlas.normal
#print axioms Poincare4D.AttachmentEdgeAtlas.normal_child
#print axioms Poincare4D.AttachmentEdgeAtlas.normal_parent
#print axioms Poincare4D.AttachmentEdgeAtlas.childModel_normal_zero_iff
#print axioms Poincare4D.AttachmentEdgeAtlas.parentModel_normal_zero_iff
#print axioms Poincare4D.AttachmentEdgeAtlas.childBoundary
#print axioms Poincare4D.AttachmentEdgeAtlas.parentBoundary
#print axioms Poincare4D.AttachmentEdgeAtlas.edgeBoundary
#print axioms Poincare4D.AttachmentEdgeAtlas.normal_child_zero_iff
#print axioms Poincare4D.AttachmentEdgeAtlas.normal_parent_zero_iff
#print axioms Poincare4D.AttachmentEdgeAtlas.normal_zero_iff
#print axioms Poincare4D.AttachmentEdgeAtlas.positive_seam_normal
#print axioms Poincare4D.AttachmentEdgeAtlas.positive_seam_not_boundary
#print axioms Poincare4D.AttachmentEdgeAtlas.chartedSpace
#print axioms Poincare4D.AttachmentEdgeAtlas.isBoundaryPoint_iff
#print axioms Poincare4D.AttachmentEdgeAtlas.manifoldBoundary_eq
#print axioms Poincare4D.AttachmentEdgeAtlas.isManifold_zero
