import AdjunctionProduct
import Mathlib.Geometry.Manifold.Instances.Real

/-! The actual interior slice of a boundary attachment: two closed half-lines
are glued only at their endpoints. Their ordinary adjunction is explicitly
homeomorphic to the real line. The previously proved locally compact product
interchange supplies the genuine four-dimensional piece-adjunction model.
No local comparison with an actual plumbing attachment is assumed or concluded. -/

noncomputable section

open scoped Manifold

set_option autoImplicit false

namespace Poincare4D.AttachmentInteriorModel

open Set Topology ContinuousMap
open DifferentialGeometry.Topology

abbrev HalfLine := Ici (0 : ℝ)

def zeroPoint (_ : Unit) : HalfLine := ⟨0, by change (0 : ℝ) ≤ 0; exact le_rfl⟩

abbrev InteriorSlice := AdjunctionSpace zeroPoint zeroPoint

def childInclusion : C(HalfLine, InteriorSlice) :=
  ⟨adjunctionCell zeroPoint zeroPoint, continuous_adjunctionCell zeroPoint zeroPoint⟩

def parentInclusion : C(HalfLine, InteriorSlice) :=
  ⟨adjunctionLower (i := zeroPoint) zeroPoint, continuous_adjunctionLower zeroPoint zeroPoint⟩

theorem seam : childInclusion (zeroPoint ()) = parentInclusion (zeroPoint ()) :=
  adjunction_coherence zeroPoint zeroPoint ()

def forwardRep : HalfLine ⊕ HalfLine → ℝ :=
  Sum.elim (fun p => p.val) (fun p => -p.val)

theorem forwardRep_rel (p q : HalfLine ⊕ HalfLine)
    (h : adjunctionRel zeroPoint zeroPoint p q) : forwardRep p = forwardRep q := by
  rcases h with ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [forwardRep, zeroPoint]

def forward : C(InteriorSlice, ℝ) :=
  ⟨Quot.lift forwardRep forwardRep_rel,
    continuous_adjunction_lift zeroPoint zeroPoint forwardRep_rel
      (continuous_subtype_val.sumElim continuous_subtype_val.neg)⟩

@[simp] theorem forward_child (p : HalfLine) : forward (childInclusion p) = p.val := rfl

@[simp] theorem forward_parent (p : HalfLine) : forward (parentInclusion p) = -p.val := rfl

def negativeRegion : Set ℝ := Iic 0

def positiveRegion : Set ℝ := Ici 0

def negativePoint (x : negativeRegion) : HalfLine := ⟨-x.val, by
  change 0 ≤ -x.val
  exact neg_nonneg.mpr x.property⟩

def positivePoint (x : positiveRegion) : HalfLine := ⟨x.val, x.property⟩

theorem continuous_negativePoint : Continuous negativePoint :=
  continuous_subtype_val.neg.subtype_mk _

theorem continuous_positivePoint : Continuous positivePoint :=
  continuous_subtype_val.subtype_mk _

theorem inverse_seam (x : ℝ) (hn : x ∈ negativeRegion) (hp : x ∈ positiveRegion) :
    parentInclusion (negativePoint ⟨x, hn⟩) = childInclusion (positivePoint ⟨x, hp⟩) := by
  have hx : x = 0 := le_antisymm hn hp
  subst x
  have hnz : negativePoint ⟨0, hn⟩ = zeroPoint () := Subtype.ext (neg_zero)
  have hpz : positivePoint ⟨0, hp⟩ = zeroPoint () := Subtype.ext rfl
  rw [hnz, hpz]
  exact seam.symm

def pieces (b : Bool) : Set ℝ := if b then positiveRegion else negativeRegion

def backwardPieces : (b : Bool) → C(pieces b, InteriorSlice) := fun b => by
  cases b
  · exact parentInclusion.comp ⟨negativePoint, continuous_negativePoint⟩
  · exact childInclusion.comp ⟨positivePoint, continuous_positivePoint⟩

theorem backwardPieces_agree (i j : Bool) (x : ℝ)
    (hi : x ∈ pieces i) (hj : x ∈ pieces j) :
    backwardPieces i ⟨x, hi⟩ = backwardPieces j ⟨x, hj⟩ := by
  cases i <;> cases j
  · rfl
  · exact inverse_seam x hi hj
  · exact (inverse_seam x hj hi).symm
  · rfl

theorem pieces_cover : ⋃ b, pieces b = univ := by
  apply eq_univ_of_forall
  intro x
  rcases le_total x 0 with hn | hp
  · exact mem_iUnion.mpr ⟨false, hn⟩
  · exact mem_iUnion.mpr ⟨true, hp⟩

theorem pieces_closed (b : Bool) : IsClosed (pieces b) := by
  cases b
  · exact isClosed_Iic
  · exact isClosed_Ici

/-- A finite closed-cover pasting proves continuity through the glued endpoint. -/
def backward : C(ℝ, InteriorSlice) :=
  ContinuousMap.liftClosedCover pieces backwardPieces backwardPieces_agree pieces_cover pieces_closed
    (locallyFinite_of_finite _)

theorem backward_negative (x : ℝ) (hx : x ∈ negativeRegion) :
    backward x = parentInclusion (negativePoint ⟨x, hx⟩) :=
  ContinuousMap.liftClosedCover_coe (S := pieces) (φ := backwardPieces)
    (hφ := backwardPieces_agree) (hcov := pieces_cover) (hclosed := pieces_closed)
    (hfinite := locallyFinite_of_finite _) (i := false) ⟨x, hx⟩

theorem backward_positive (x : ℝ) (hx : x ∈ positiveRegion) :
    backward x = childInclusion (positivePoint ⟨x, hx⟩) :=
  ContinuousMap.liftClosedCover_coe (S := pieces) (φ := backwardPieces)
    (hφ := backwardPieces_agree) (hcov := pieces_cover) (hclosed := pieces_closed)
    (hfinite := locallyFinite_of_finite _) (i := true) ⟨x, hx⟩

theorem backward_forward (x : InteriorSlice) : backward (forward x) = x := by
  induction x using Quot.ind with
  | mk p =>
    cases p with
    | inl p =>
      change backward p.val = childInclusion p
      rw [backward_positive p.val p.property]
      rfl
    | inr p =>
      change backward (-p.val) = parentInclusion p
      rw [backward_negative (-p.val) (by change -p.val ≤ 0; exact neg_nonpos.mpr p.property)]
      congr 1
      apply Subtype.ext
      exact neg_neg p.val

theorem forward_backward (x : ℝ) : forward (backward x) = x := by
  by_cases hx : x ∈ negativeRegion
  · rw [backward_negative x hx, forward_parent]
    change - -x = x
    exact neg_neg x
  · have hp : x ∈ positiveRegion := by
      change 0 ≤ x
      change ¬x ≤ 0 at hx
      exact le_of_not_ge hx
    rw [backward_positive x hp, forward_child]
    rfl

/-- The two actual closed rays, identified only at zero, form the real line. -/
def sliceHomeomorph : InteriorSlice ≃ₜ ℝ where
  toFun := forward
  invFun := backward
  left_inv := backward_forward
  right_inv := forward_backward
  continuous_toFun := forward.continuous
  continuous_invFun := backward.continuous

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- An explicit normal coordinate followed by three unchanged Cartesian coordinates. -/
def normalTangentHomeomorph : (ℝ × E3) ≃ₜ E4 where
  toFun p := WithLp.toLp 2 (Fin.cons p.1 p.2)
  invFun q := (q 0, WithLp.toLp 2 (Fin.tail q))
  left_inv p := by
    apply Prod.ext
    · rfl
    · ext j
      rfl
  right_inv q := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  continuous_toFun := by
    apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact continuous_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
  continuous_invFun := by
    apply Continuous.prodMk
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    · apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      exact continuous_pi fun k => (EuclideanSpace.proj (𝕜 := ℝ) k.succ).continuous

@[simp] theorem normalTangentHomeomorph_zero (p : ℝ × E3) :
    normalTangentHomeomorph p 0 = p.1 := rfl

@[simp] theorem normalTangentHomeomorph_succ (p : ℝ × E3) (j : Fin 3) :
    normalTangentHomeomorph p j.succ = p.2 j := rfl

/-- This is the actual adjunction of the two four-dimensional half-spaces. -/
abbrev InteriorFour :=
  AttachmentManifoldRoute.AdjunctionProduct.ProductSpace zeroPoint zeroPoint E3

def childInclusionFour : HalfLine × E3 → InteriorFour :=
  adjunctionCell (Prod.map zeroPoint id) (Prod.map zeroPoint id)

def parentInclusionFour : HalfLine × E3 → InteriorFour :=
  adjunctionLower (i := Prod.map zeroPoint id) (Prod.map zeroPoint id)

/-- Quotient/product interchange is the previously proved theorem with locally
compact factor E3, followed by the actual signed-ray and finite-coordinate maps. -/
def interiorModel : InteriorFour ≃ₜ E4 :=
  (AttachmentManifoldRoute.AdjunctionProduct.productHomeomorph zeroPoint zeroPoint).trans
    ((sliceHomeomorph.prodCongr (Homeomorph.refl E3)).trans normalTangentHomeomorph)

@[simp] theorem interiorModel_child (p : HalfLine × E3) :
    interiorModel (childInclusionFour p) = normalTangentHomeomorph (p.1.val, p.2) := rfl

@[simp] theorem interiorModel_parent (p : HalfLine × E3) :
    interiorModel (parentInclusionFour p) = normalTangentHomeomorph (-p.1.val, p.2) := rfl

@[simp] theorem interiorModel_child_zero (p : HalfLine × E3) :
    interiorModel (childInclusionFour p) 0 = p.1.val := rfl

@[simp] theorem interiorModel_parent_zero (p : HalfLine × E3) :
    interiorModel (parentInclusionFour p) 0 = -p.1.val := rfl

@[simp] theorem interiorModel_child_succ (p : HalfLine × E3) (j : Fin 3) :
    interiorModel (childInclusionFour p) j.succ = p.2 j := rfl

@[simp] theorem interiorModel_parent_succ (p : HalfLine × E3) (j : Fin 3) :
    interiorModel (parentInclusionFour p) j.succ = p.2 j := rfl

def gluedTrace : Set InteriorFour := range (fun z : E3 => childInclusionFour (zeroPoint (), z))

/-- Coordinate zero detects precisely the whole glued trace; the tangential
coordinates are Cartesian and include their origin without a polar exclusion. -/
theorem normal_zero_iff_gluedTrace (x : InteriorFour) :
    interiorModel x 0 = 0 ↔ x ∈ gluedTrace := by
  constructor
  · intro hx
    induction x using Quot.ind with
    | mk p =>
      cases p with
      | inl p =>
        refine ⟨p.2, ?_⟩
        change p.1.val = 0 at hx
        have hz : p.1 = zeroPoint () := Subtype.ext hx
        change childInclusionFour (zeroPoint (), p.2) = childInclusionFour (p.1, p.2)
        rw [← hz]
      | inr p =>
        change -p.1.val = 0 at hx
        have hz : p.1 = zeroPoint () := Subtype.ext (neg_eq_zero.mp hx)
        refine ⟨p.2, ?_⟩
        change childInclusionFour (zeroPoint (), p.2) = parentInclusionFour (p.1, p.2)
        rw [hz]
        exact adjunction_coherence (Prod.map zeroPoint id) (Prod.map zeroPoint id) ((), p.2)
  · rintro ⟨z, rfl⟩
    rfl

@[instance_reducible]
def chartedSpace : ChartedSpace E4 InteriorFour where
  atlas := {interiorModel.toOpenPartialHomeomorph}
  chartAt _ := interiorModel.toOpenPartialHomeomorph
  mem_chart_source _ := by trivial
  chart_mem_atlas _ := rfl

theorem isManifold_zero :
    letI := chartedSpace
    IsManifold 𝓘(ℝ, E4) 0 InteriorFour := by
  infer_instance

end Poincare4D.AttachmentInteriorModel

#print axioms Poincare4D.AttachmentInteriorModel.HalfLine
#print axioms Poincare4D.AttachmentInteriorModel.zeroPoint
#print axioms Poincare4D.AttachmentInteriorModel.InteriorSlice
#print axioms Poincare4D.AttachmentInteriorModel.childInclusion
#print axioms Poincare4D.AttachmentInteriorModel.parentInclusion
#print axioms Poincare4D.AttachmentInteriorModel.seam
#print axioms Poincare4D.AttachmentInteriorModel.forwardRep
#print axioms Poincare4D.AttachmentInteriorModel.forwardRep_rel
#print axioms Poincare4D.AttachmentInteriorModel.forward
#print axioms Poincare4D.AttachmentInteriorModel.forward_child
#print axioms Poincare4D.AttachmentInteriorModel.forward_parent
#print axioms Poincare4D.AttachmentInteriorModel.negativeRegion
#print axioms Poincare4D.AttachmentInteriorModel.positiveRegion
#print axioms Poincare4D.AttachmentInteriorModel.negativePoint
#print axioms Poincare4D.AttachmentInteriorModel.positivePoint
#print axioms Poincare4D.AttachmentInteriorModel.continuous_negativePoint
#print axioms Poincare4D.AttachmentInteriorModel.continuous_positivePoint
#print axioms Poincare4D.AttachmentInteriorModel.inverse_seam
#print axioms Poincare4D.AttachmentInteriorModel.pieces
#print axioms Poincare4D.AttachmentInteriorModel.backwardPieces
#print axioms Poincare4D.AttachmentInteriorModel.backwardPieces_agree
#print axioms Poincare4D.AttachmentInteriorModel.pieces_cover
#print axioms Poincare4D.AttachmentInteriorModel.pieces_closed
#print axioms Poincare4D.AttachmentInteriorModel.backward
#print axioms Poincare4D.AttachmentInteriorModel.backward_negative
#print axioms Poincare4D.AttachmentInteriorModel.backward_positive
#print axioms Poincare4D.AttachmentInteriorModel.backward_forward
#print axioms Poincare4D.AttachmentInteriorModel.forward_backward
#print axioms Poincare4D.AttachmentInteriorModel.sliceHomeomorph
#print axioms Poincare4D.AttachmentInteriorModel.E3
#print axioms Poincare4D.AttachmentInteriorModel.E4
#print axioms Poincare4D.AttachmentInteriorModel.normalTangentHomeomorph
#print axioms Poincare4D.AttachmentInteriorModel.normalTangentHomeomorph_zero
#print axioms Poincare4D.AttachmentInteriorModel.normalTangentHomeomorph_succ
#print axioms Poincare4D.AttachmentInteriorModel.InteriorFour
#print axioms Poincare4D.AttachmentInteriorModel.childInclusionFour
#print axioms Poincare4D.AttachmentInteriorModel.parentInclusionFour
#print axioms Poincare4D.AttachmentInteriorModel.interiorModel
#print axioms Poincare4D.AttachmentInteriorModel.interiorModel_child
#print axioms Poincare4D.AttachmentInteriorModel.interiorModel_parent
#print axioms Poincare4D.AttachmentInteriorModel.interiorModel_child_zero
#print axioms Poincare4D.AttachmentInteriorModel.interiorModel_parent_zero
#print axioms Poincare4D.AttachmentInteriorModel.interiorModel_child_succ
#print axioms Poincare4D.AttachmentInteriorModel.interiorModel_parent_succ
#print axioms Poincare4D.AttachmentInteriorModel.gluedTrace
#print axioms Poincare4D.AttachmentInteriorModel.normal_zero_iff_gluedTrace
#print axioms Poincare4D.AttachmentInteriorModel.chartedSpace
#print axioms Poincare4D.AttachmentInteriorModel.isManifold_zero
