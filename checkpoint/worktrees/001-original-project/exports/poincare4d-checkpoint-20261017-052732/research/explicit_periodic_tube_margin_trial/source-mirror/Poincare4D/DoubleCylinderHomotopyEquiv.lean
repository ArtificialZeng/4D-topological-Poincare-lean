import Poincare4D.MappingCylinderFreeEndStrong

/-! Actual homotopy invariance of a double mapping cylinder when one leg
is a closed embedded homotopy equivalence. A pointwise seam-fixed homotopy
has already been constructed by rectangular strictification; here it is
descended through the actual quotient. Reversing the cylinder identifies
the two choices of mapping-cylinder leg. -/

noncomputable section

namespace Poincare4D.DoubleCylinderHomotopyEquiv

open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy

variable {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]

abbrev Span (i : C(A, B)) (f : C(A, X)) := AdjunctionSpace (freeEnd i) f

def cell (i : C(A, B)) (f : C(A, X)) : C(MappingCylinder i, Span i f) :=
  ⟨adjunctionCell (freeEnd i) f, continuous_adjunctionCell (freeEnd i) f⟩

def lower (i : C(A, B)) (f : C(A, X)) : C(X, Span i f) :=
  ⟨adjunctionLower (i := freeEnd i) f, continuous_adjunctionLower (freeEnd i) f⟩

theorem seam (i : C(A, B)) (f : C(A, X)) (a : A) :
    cell i f (freeEnd i a) = lower i f (f a) := adjunction_coherence (freeEnd i) f a

def flipCylinder (i : C(A, B)) (f : C(A, X)) : C(MappingCylinder i, Span f i) :=
  mappingCylinderDesc i
    ⟨fun p => cell f i (mappingCylinderProduct f (p.1, unitInterval.symm p.2)),
      (cell f i).continuous.comp ((mappingCylinderProduct f).continuous.comp
        (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)))⟩
    (lower f i) (fun a => by
      change cell f i (mappingCylinderProduct f (a, unitInterval.symm 0)) = lower f i (i a)
      rw [unitInterval.symm_zero]
      exact seam f i a)

theorem flipCylinder_original (i : C(A, B)) (f : C(A, X)) (b : B) :
    flipCylinder i f (mappingCylinderOriginal i b) = lower f i b := rfl

theorem flipCylinder_product (i : C(A, B)) (f : C(A, X)) (a : A) (t : I) :
    flipCylinder i f (mappingCylinderProduct i (a, t)) =
      cell f i (mappingCylinderProduct f (a, unitInterval.symm t)) := rfl

def flipParent (i : C(A, B)) (f : C(A, X)) : C(X, Span f i) :=
  (cell f i).comp (mappingCylinderOriginal f)

theorem flipCylinder_freeEnd (i : C(A, B)) (f : C(A, X)) (a : A) :
    flipCylinder i f (freeEnd i a) = flipParent i f (f a) := by
  change cell f i (mappingCylinderProduct f (a, unitInterval.symm 1)) =
    cell f i (mappingCylinderOriginal f (f a))
  rw [unitInterval.symm_one, mappingCylinder_seam]

def flipRep (i : C(A, B)) (f : C(A, X)) : MappingCylinder i ⊕ X → Span f i :=
  Sum.elim (flipCylinder i f) (flipParent i f)

theorem flipRep_rel (i : C(A, B)) (f : C(A, X))
    (p q : MappingCylinder i ⊕ X) (h : adjunctionRel (freeEnd i) f p q) :
    flipRep i f p = flipRep i f q := by
  rcases h with ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact flipCylinder_freeEnd i f a
  · exact (flipCylinder_freeEnd i f a).symm

def flip (i : C(A, B)) (f : C(A, X)) : C(Span i f, Span f i) :=
  ⟨Quot.lift (flipRep i f) (flipRep_rel i f), continuous_adjunction_lift (freeEnd i) f
    (flipRep_rel i f) ((flipCylinder i f).continuous.sumElim (flipParent i f).continuous)⟩

theorem flip_cell (i : C(A, B)) (f : C(A, X)) (q : MappingCylinder i) :
    flip i f (cell i f q) = flipCylinder i f q := rfl

theorem flip_lower (i : C(A, B)) (f : C(A, X)) (x : X) :
    flip i f (lower i f x) = flipParent i f x := rfl

theorem flip_flip (i : C(A, B)) (f : C(A, X)) (q : Span i f) :
    flip f i (flip i f q) = q := by
  induction q using Quot.ind with
  | mk q =>
    cases q with
    | inl q =>
      change flip f i (flip i f (cell i f q)) = cell i f q
      induction q using Quot.ind with
      | mk q =>
        cases q with
        | inl p =>
          change flip f i (flip i f (cell i f (mappingCylinderProduct i p))) = _
          rw [flip_cell, flipCylinder_product, flip_cell, flipCylinder_product, unitInterval.symm_symm]
          cases p
          rfl
        | inr b =>
          change flip f i (flip i f (cell i f (mappingCylinderOriginal i b))) = _
          rw [flip_cell, flipCylinder_original, flip_lower]
          rfl
    | inr x =>
      change flip f i (flip i f (lower i f x)) = lower i f x
      rw [flip_lower]
      change flip f i (cell f i (mappingCylinderOriginal f x)) = _
      rw [flip_cell, flipCylinder_original]

def flipHomeomorph (i : C(A, B)) (f : C(A, X)) : Span i f ≃ₜ Span f i where
  toFun := flip i f
  invFun := flip f i
  left_inv := flip_flip i f
  right_inv := flip_flip f i
  continuous_toFun := (flip i f).continuous
  continuous_invFun := (flip f i).continuous

def retractionRep (e : A ≃ₕ X) (i : C(A, B)) : MappingCylinder e.toFun ⊕ B → B :=
  Sum.elim (i.comp (freeRetraction e)) id

theorem retractionRep_rel (e : A ≃ₕ X) (i : C(A, B))
    (p q : MappingCylinder e.toFun ⊕ B) (h : adjunctionRel (freeEnd e.toFun) i p q) :
    retractionRep e i p = retractionRep e i q := by
  have hseam (a : A) : retractionRep e i (Sum.inl (freeEnd e.toFun a)) =
      retractionRep e i (Sum.inr (i a)) := congrArg i (freeRetraction_freeEnd e a)
  rcases h with ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hseam a
  · exact (hseam a).symm

def retraction (e : A ≃ₕ X) (i : C(A, B)) : C(Span e.toFun i, B) :=
  ⟨Quot.lift (retractionRep e i) (retractionRep_rel e i),
    continuous_adjunction_lift (freeEnd e.toFun) i (retractionRep_rel e i)
      ((i.comp (freeRetraction e)).continuous.sumElim continuous_id)⟩

theorem retraction_lower (e : A ≃ₕ X) (i : C(A, B)) (b : B) :
    retraction e i (lower e.toFun i b) = b := rfl

def returnRep (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) (i : C(A, B))
    (t : I) : MappingCylinder e.toFun ⊕ B → Span e.toFun i :=
  Sum.elim (fun q => cell e.toFun i (MappingCylinderFreeEndStrong.relativeHomotopy e hf (t, q)))
    (lower e.toFun i)

theorem returnRep_rel (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) (i : C(A, B))
    (t : I) (p q : MappingCylinder e.toFun ⊕ B) (h : adjunctionRel (freeEnd e.toFun) i p q) :
    returnRep e hf i t p = returnRep e hf i t q := by
  have hseam (a : A) : returnRep e hf i t (Sum.inl (freeEnd e.toFun a)) =
      returnRep e hf i t (Sum.inr (i a)) := by
    change cell e.toFun i (MappingCylinderFreeEndStrong.relativeHomotopy e hf (t, freeEnd e.toFun a)) = _
    rw [MappingCylinderFreeEndStrong.relativeHomotopy_fixed]
    exact seam e.toFun i a
  rcases h with ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hseam a
  · exact (hseam a).symm

def returnFun (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) (i : C(A, B))
    (p : I × Span e.toFun i) : Span e.toFun i :=
  Quot.lift (returnRep e hf i p.1) (returnRep_rel e hf i p.1) p.2

theorem continuous_returnFun (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) (i : C(A, B)) :
    Continuous (returnFun e hf i) := by
  apply (isQuotientMap_adjunctionMk (freeEnd e.toFun) i).continuous_lift_prod_right
  have he : (fun p : I × (MappingCylinder e.toFun ⊕ B) =>
      returnFun e hf i (p.1, adjunctionMk (freeEnd e.toFun) i p.2)) =
      (Sum.elim
        (fun p : I × MappingCylinder e.toFun =>
          cell e.toFun i (MappingCylinderFreeEndStrong.relativeHomotopy e hf p))
        (fun p : I × B => lower e.toFun i p.2)) ∘ Homeomorph.prodSumDistrib := by
    funext p
    rcases p with ⟨t, q | b⟩ <;> rfl
  rw [he]
  exact (((cell e.toFun i).continuous.comp
    (MappingCylinderFreeEndStrong.relativeHomotopy e hf).continuous).sumElim
      ((lower e.toFun i).continuous.comp continuous_snd)).comp Homeomorph.prodSumDistrib.continuous

theorem returnFun_zero (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) (i : C(A, B))
    (q : Span e.toFun i) :
    returnFun e hf i (0, q) = lower e.toFun i (retraction e i q) := by
  induction q using Quot.ind with
  | mk q =>
    cases q with
    | inl q =>
      change cell e.toFun i (MappingCylinderFreeEndStrong.relativeHomotopy e hf (0, q)) =
        lower e.toFun i (i (freeRetraction e q))
      rw [(MappingCylinderFreeEndStrong.relativeHomotopy e hf).apply_zero]
      exact seam e.toFun i (freeRetraction e q)
    | inr b => rfl

theorem returnFun_one (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) (i : C(A, B))
    (q : Span e.toFun i) : returnFun e hf i (1, q) = q := by
  induction q using Quot.ind with
  | mk q =>
    cases q with
    | inl q =>
      change cell e.toFun i (MappingCylinderFreeEndStrong.relativeHomotopy e hf (1, q)) = cell e.toFun i q
      rw [(MappingCylinderFreeEndStrong.relativeHomotopy e hf).apply_one]
      rfl
    | inr b => rfl

def returnHomotopy (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) (i : C(A, B)) :
    ((lower e.toFun i).comp (retraction e i)).Homotopy (ContinuousMap.id (Span e.toFun i)) where
  toFun := returnFun e hf i
  continuous_toFun := continuous_returnFun e hf i
  map_zero_left := returnFun_zero e hf i
  map_one_left := returnFun_one e hf i

/-- The forward map is exactly the untouched branch, whose image is fixed
pointwise by the actual descended homotopy. -/
def lowerEquiv (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) (i : C(A, B)) :
    B ≃ₕ Span e.toFun i where
  toFun := lower e.toFun i
  invFun := retraction e i
  left_inv := by
    have he : (retraction e i).comp (lower e.toFun i) = ContinuousMap.id B := by
      ext b
      rfl
    rw [he]
  right_inv := ⟨returnHomotopy e hf i⟩

/-- With the cylinder on the other leg, the forward map is exactly the
original child followed by the actual outer adjunction map. -/
def childEquiv (i : C(A, B)) (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) :
    B ≃ₕ Span i e.toFun :=
  (lowerEquiv e hf i).trans (flipHomeomorph i e.toFun).symm.toHomotopyEquiv

theorem childEquiv_apply (i : C(A, B)) (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) (b : B) :
    childEquiv i e hf b = cell i e.toFun (mappingCylinderOriginal i b) := rfl

end Poincare4D.DoubleCylinderHomotopyEquiv
