import QuadrantHalfPlane
import DifferentialGeometry.Topology.Attachment.Basic
import DifferentialGeometry.Topology.ClosedCover
import Mathlib.Topology.Homeomorph.Lemmas

/-! The actual two-dimensional normal slice at the edge of a partial
boundary attachment. A quadrant is glued to a half-plane along the positive
boundary ray. The resulting actual quotient is explicitly a half-plane.
No chart of an actual four-dimensional attachment is assumed or concluded. -/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.AttachmentManifoldRoute

open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology PlumbingCorner

abbrev Ray := Ici (0 : ℝ)

def childRay (s : Ray) : Quadrant := ⟨((s : ℝ), 0), s.2, le_rfl⟩

def parentRay (s : Ray) : HalfPlane := ⟨((s : ℝ), 0), le_rfl⟩

abbrev EdgeSlice := AdjunctionSpace childRay parentRay

def childInclusion : C(Quadrant, EdgeSlice) :=
  ⟨adjunctionCell childRay parentRay, continuous_adjunctionCell childRay parentRay⟩

def parentInclusion : C(HalfPlane, EdgeSlice) :=
  ⟨adjunctionLower (i := childRay) parentRay, continuous_adjunctionLower childRay parentRay⟩

theorem seam (s : Ray) : childInclusion (childRay s) = parentInclusion (parentRay s) :=
  adjunction_coherence childRay parentRay s

def childModel (p : Quadrant) : HalfPlane :=
  ⟨(p.1.2, Real.sqrt p.1.1), Real.sqrt_nonneg _⟩

def parentModel (p : HalfPlane) : HalfPlane :=
  ⟨(-((squareRoot p).1.2), (squareRoot p).1.1), (squareRoot p).2.1⟩

theorem continuous_childModel : Continuous childModel := by
  apply Continuous.subtype_mk
  fun_prop

theorem continuous_parentModel : Continuous parentModel :=
  (((continuous_snd.comp (continuous_subtype_val.comp continuous_squareRoot)).neg).prodMk
    (continuous_fst.comp (continuous_subtype_val.comp continuous_squareRoot))).subtype_mk _

theorem model_seam (s : Ray) : childModel (childRay s) = parentModel (parentRay s) := by
  have hr : radius ((s : ℝ), 0) = (s : ℝ) := by
    simpa [radius] using Real.sqrt_sq s.2
  apply Subtype.ext
  change (0, Real.sqrt (s : ℝ)) =
    (-Real.sqrt ((radius ((s : ℝ), 0) - (s : ℝ)) / 2),
      Real.sqrt ((radius ((s : ℝ), 0) + (s : ℝ)) / 2))
  rw [hr]
  simp only [sub_self, zero_div, Real.sqrt_zero, neg_zero]
  congr 1
  congr 1
  ring

def forwardRep : Quadrant ⊕ HalfPlane → HalfPlane := Sum.elim childModel parentModel

theorem forwardRep_rel (p q : Quadrant ⊕ HalfPlane)
    (h : adjunctionRel childRay parentRay p q) : forwardRep p = forwardRep q := by
  rcases h with ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact model_seam s
  · exact (model_seam s).symm

def forward : C(EdgeSlice, HalfPlane) :=
  ⟨Quot.lift forwardRep forwardRep_rel,
    continuous_adjunction_lift childRay parentRay forwardRep_rel
      (continuous_childModel.sumElim continuous_parentModel)⟩

theorem forward_child (p : Quadrant) : forward (childInclusion p) = childModel p := rfl

theorem forward_parent (p : HalfPlane) : forward (parentInclusion p) = parentModel p := rfl

def leftRegion : Set HalfPlane := {p | p.1.1 ≤ 0}

def rightRegion : Set HalfPlane := {p | 0 ≤ p.1.1}

def leftPoint (p : leftRegion) : HalfPlane :=
  ⟨(p.1.1.2 ^ 2 - p.1.1.1 ^ 2, -2 * p.1.1.1 * p.1.1.2), by
    have hu : p.1.1.1 ≤ 0 := p.2
    have hv : 0 ≤ p.1.1.2 := p.1.2
    have h := mul_nonneg (neg_nonneg.mpr hu) hv
    nlinarith⟩

def rightPoint (p : rightRegion) : Quadrant :=
  ⟨(p.1.1.2 ^ 2, p.1.1.1), sq_nonneg _, p.2⟩

theorem continuous_leftPoint : Continuous leftPoint := by
  apply Continuous.subtype_mk
  fun_prop

theorem continuous_rightPoint : Continuous rightPoint := by
  apply Continuous.subtype_mk
  fun_prop

theorem inverse_seam (p : HalfPlane) (hl : p ∈ leftRegion) (hr : p ∈ rightRegion) :
    parentInclusion (leftPoint ⟨p, hl⟩) = childInclusion (rightPoint ⟨p, hr⟩) := by
  have hu : p.1.1 = 0 := le_antisymm hl hr
  let s : Ray := ⟨p.1.2 ^ 2, by change 0 ≤ p.1.2 ^ 2; positivity⟩
  have hleft : leftPoint ⟨p, hl⟩ = parentRay s := by
    apply Subtype.ext
    simp [leftPoint, parentRay, s, hu]
  have hright : rightPoint ⟨p, hr⟩ = childRay s := by
    apply Subtype.ext
    simp [rightPoint, childRay, s, hu]
  rw [hleft, hright]
  exact (seam s).symm

def pieces (b : Bool) : Set HalfPlane := if b then rightRegion else leftRegion

def backwardPieces : (b : Bool) → C(pieces b, EdgeSlice) := fun b => by
  cases b
  · exact parentInclusion.comp ⟨leftPoint, continuous_leftPoint⟩
  · exact childInclusion.comp ⟨rightPoint, continuous_rightPoint⟩

theorem backwardPieces_agree (i j : Bool) (p : HalfPlane)
    (hi : p ∈ pieces i) (hj : p ∈ pieces j) :
    backwardPieces i ⟨p, hi⟩ = backwardPieces j ⟨p, hj⟩ := by
  cases i <;> cases j
  · rfl
  · exact inverse_seam p hi hj
  · exact (inverse_seam p hj hi).symm
  · rfl

theorem pieces_cover : ⋃ b, pieces b = univ := by
  apply eq_univ_of_forall
  intro p
  rcases le_total p.1.1 0 with hl | hr
  · exact mem_iUnion.mpr ⟨false, hl⟩
  · exact mem_iUnion.mpr ⟨true, hr⟩

theorem pieces_closed (b : Bool) : IsClosed (pieces b) := by
  cases b
  · exact isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const
  · exact isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)

def backward : C(HalfPlane, EdgeSlice) :=
  ContinuousMap.liftClosedCover pieces backwardPieces backwardPieces_agree pieces_cover pieces_closed
    (locallyFinite_of_finite _)

theorem backward_left (p : HalfPlane) (hp : p ∈ leftRegion) :
    backward p = parentInclusion (leftPoint ⟨p, hp⟩) :=
  ContinuousMap.liftClosedCover_coe (S := pieces) (φ := backwardPieces)
    (hφ := backwardPieces_agree) (hcov := pieces_cover) (hclosed := pieces_closed)
    (hfinite := locallyFinite_of_finite _) (i := false) ⟨p, hp⟩

theorem backward_right (p : HalfPlane) (hp : p ∈ rightRegion) :
    backward p = childInclusion (rightPoint ⟨p, hp⟩) :=
  ContinuousMap.liftClosedCover_coe (S := pieces) (φ := backwardPieces)
    (hφ := backwardPieces_agree) (hcov := pieces_cover) (hclosed := pieces_closed)
    (hfinite := locallyFinite_of_finite _) (i := true) ⟨p, hp⟩

theorem childModel_rightPoint (p : rightRegion) : childModel (rightPoint p) = p.1 := by
  apply Subtype.ext
  change (p.1.1.1, Real.sqrt (p.1.1.2 ^ 2)) = p.1.1
  rw [Real.sqrt_sq p.1.2]

theorem parentModel_leftPoint (p : leftRegion) : parentModel (leftPoint p) = p.1 := by
  let q : Quadrant := ⟨(p.1.1.2, -p.1.1.1), p.1.2, neg_nonneg.mpr p.2⟩
  have hq : leftPoint p = squareMap q := by
    apply Subtype.ext
    apply Prod.ext <;> dsimp [leftPoint, squareMap, q] <;> ring
  apply Subtype.ext
  change (-((squareRoot (leftPoint p)).1.2), (squareRoot (leftPoint p)).1.1) = p.1.1
  rw [hq, squareRoot_squareMap]
  change (-(-p.1.1.1), p.1.1.2) = p.1.1
  simp

theorem rightPoint_childModel (p : Quadrant) :
    rightPoint ⟨childModel p, p.2.2⟩ = p := by
  apply Subtype.ext
  change (Real.sqrt p.1.1 ^ 2, p.1.2) = p.1
  rw [Real.sq_sqrt p.2.1]

theorem parentModel_mem_left (p : HalfPlane) : parentModel p ∈ leftRegion :=
  neg_nonpos.mpr (squareRoot p).2.2

theorem leftPoint_parentModel (p : HalfPlane) :
    leftPoint ⟨parentModel p, parentModel_mem_left p⟩ = p := by
  calc
    leftPoint ⟨parentModel p, parentModel_mem_left p⟩ = squareMap (squareRoot p) := by
      apply Subtype.ext
      apply Prod.ext <;> dsimp [leftPoint, parentModel, squareMap] <;> ring
    _ = p := squareMap_squareRoot p

theorem backward_forward (x : EdgeSlice) : backward (forward x) = x := by
  induction x using Quot.ind with
  | mk p =>
    cases p with
    | inl p =>
      change backward (childModel p) = childInclusion p
      rw [backward_right (childModel p) p.2.2, rightPoint_childModel]
    | inr p =>
      change backward (parentModel p) = parentInclusion p
      rw [backward_left (parentModel p) (parentModel_mem_left p), leftPoint_parentModel]

theorem forward_backward (p : HalfPlane) : forward (backward p) = p := by
  by_cases hl : p ∈ leftRegion
  · rw [backward_left p hl, forward_parent]
    exact parentModel_leftPoint ⟨p, hl⟩
  · have hr : p ∈ rightRegion := by
      change 0 ≤ p.1.1
      change ¬ p.1.1 ≤ 0 at hl
      exact le_of_not_ge hl
    rw [backward_right p hr, forward_child]
    exact childModel_rightPoint ⟨p, hr⟩

/-- A proved normal-slice flattening of the actual closed partial-boundary
adjunction, not a supplied manifold or edge-chart field. -/
def edgeSliceHomeomorph : EdgeSlice ≃ₜ HalfPlane where
  toFun := forward
  invFun := backward
  left_inv := backward_forward
  right_inv := forward_backward
  continuous_toFun := forward.continuous
  continuous_invFun := backward.continuous

/-- The two untouched tangential real coordinates give the corresponding
four-dimensional edge model, with its actual quotient-product topology. -/
def edgeProductHomeomorph : (EdgeSlice × (ℝ × ℝ)) ≃ₜ (HalfPlane × (ℝ × ℝ)) :=
  edgeSliceHomeomorph.prodCongr (Homeomorph.refl _)

end Poincare4D.AttachmentManifoldRoute

#print axioms Poincare4D.AttachmentManifoldRoute.Ray
#print axioms Poincare4D.AttachmentManifoldRoute.childRay
#print axioms Poincare4D.AttachmentManifoldRoute.parentRay
#print axioms Poincare4D.AttachmentManifoldRoute.EdgeSlice
#print axioms Poincare4D.AttachmentManifoldRoute.childInclusion
#print axioms Poincare4D.AttachmentManifoldRoute.parentInclusion
#print axioms Poincare4D.AttachmentManifoldRoute.seam
#print axioms Poincare4D.AttachmentManifoldRoute.childModel
#print axioms Poincare4D.AttachmentManifoldRoute.parentModel
#print axioms Poincare4D.AttachmentManifoldRoute.continuous_childModel
#print axioms Poincare4D.AttachmentManifoldRoute.continuous_parentModel
#print axioms Poincare4D.AttachmentManifoldRoute.model_seam
#print axioms Poincare4D.AttachmentManifoldRoute.forwardRep
#print axioms Poincare4D.AttachmentManifoldRoute.forwardRep_rel
#print axioms Poincare4D.AttachmentManifoldRoute.forward
#print axioms Poincare4D.AttachmentManifoldRoute.forward_child
#print axioms Poincare4D.AttachmentManifoldRoute.forward_parent
#print axioms Poincare4D.AttachmentManifoldRoute.leftRegion
#print axioms Poincare4D.AttachmentManifoldRoute.rightRegion
#print axioms Poincare4D.AttachmentManifoldRoute.leftPoint
#print axioms Poincare4D.AttachmentManifoldRoute.rightPoint
#print axioms Poincare4D.AttachmentManifoldRoute.continuous_leftPoint
#print axioms Poincare4D.AttachmentManifoldRoute.continuous_rightPoint
#print axioms Poincare4D.AttachmentManifoldRoute.inverse_seam
#print axioms Poincare4D.AttachmentManifoldRoute.pieces
#print axioms Poincare4D.AttachmentManifoldRoute.backwardPieces
#print axioms Poincare4D.AttachmentManifoldRoute.backwardPieces_agree
#print axioms Poincare4D.AttachmentManifoldRoute.pieces_cover
#print axioms Poincare4D.AttachmentManifoldRoute.pieces_closed
#print axioms Poincare4D.AttachmentManifoldRoute.backward
#print axioms Poincare4D.AttachmentManifoldRoute.backward_left
#print axioms Poincare4D.AttachmentManifoldRoute.backward_right
#print axioms Poincare4D.AttachmentManifoldRoute.childModel_rightPoint
#print axioms Poincare4D.AttachmentManifoldRoute.parentModel_leftPoint
#print axioms Poincare4D.AttachmentManifoldRoute.rightPoint_childModel
#print axioms Poincare4D.AttachmentManifoldRoute.parentModel_mem_left
#print axioms Poincare4D.AttachmentManifoldRoute.leftPoint_parentModel
#print axioms Poincare4D.AttachmentManifoldRoute.backward_forward
#print axioms Poincare4D.AttachmentManifoldRoute.forward_backward
#print axioms Poincare4D.AttachmentManifoldRoute.edgeSliceHomeomorph
#print axioms Poincare4D.AttachmentManifoldRoute.edgeProductHomeomorph
