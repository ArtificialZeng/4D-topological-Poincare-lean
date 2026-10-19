import Poincare4D.MappingCylinderHomotopy

/-! A strict retraction of an actual double mapping cylinder onto its
child, when the other attaching leg is an ordinary homotopy equivalence.
The actual left inverse homotopy is used along the cylinder. This proves
a genuine one-sided retraction; no seam-relative right inverse homotopy
or full homotopy-pushout invariance is assumed or asserted. -/

noncomputable section

namespace Poincare4D.DoubleCylinderRetraction

open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy

variable {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]

/-- The cylinder is attached to the actual child at its zero end. -/
abbrev DoubleCylinder (i : C(A, B)) (e : A ≃ₕ X) :=
  AdjunctionSpace (freeEnd i) e.toFun

/-- At cylinder height zero the left inverse homotopy is at its identity
end; at the free end it is at `g f`, so the parent map agrees exactly. -/
def cylinderToChild (i : C(A, B)) (e : A ≃ₕ X) : C(MappingCylinder i, B) :=
  mappingCylinderDesc i
    ⟨fun p => i (inverseHomotopy e (unitInterval.symm p.2, p.1)),
      i.continuous.comp ((inverseHomotopy e).continuous.comp
        ((unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst))⟩
    (ContinuousMap.id B) (fun a => by
      change i (inverseHomotopy e (unitInterval.symm 0, a)) = i a
      rw [unitInterval.symm_zero, (inverseHomotopy e).apply_one]
      rfl)

theorem cylinderToChild_original (i : C(A, B)) (e : A ≃ₕ X) (b : B) :
    cylinderToChild i e (mappingCylinderOriginal i b) = b := rfl

theorem cylinderToChild_product (i : C(A, B)) (e : A ≃ₕ X) (a : A) (t : I) :
    cylinderToChild i e (mappingCylinderProduct i (a, t)) =
      i (inverseHomotopy e (unitInterval.symm t, a)) := rfl

theorem cylinderToChild_freeEnd (i : C(A, B)) (e : A ≃ₕ X) (a : A) :
    cylinderToChild i e (freeEnd i a) = i (e.invFun (e.toFun a)) := by
  change i (inverseHomotopy e (unitInterval.symm 1, a)) = _
  rw [unitInterval.symm_one, (inverseHomotopy e).apply_zero]
  rfl

def retractionRep (i : C(A, B)) (e : A ≃ₕ X) : MappingCylinder i ⊕ X → B :=
  Sum.elim (cylinderToChild i e) (i.comp e.invFun)

theorem retractionRep_rel (i : C(A, B)) (e : A ≃ₕ X)
    (p q : MappingCylinder i ⊕ X) (h : adjunctionRel (freeEnd i) e.toFun p q) :
    retractionRep i e p = retractionRep i e q := by
  rcases h with ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact cylinderToChild_freeEnd i e a
  · exact (cylinderToChild_freeEnd i e a).symm

def retraction (i : C(A, B)) (e : A ≃ₕ X) : C(DoubleCylinder i e, B) :=
  ⟨Quot.lift (retractionRep i e) (retractionRep_rel i e),
    continuous_adjunction_lift (freeEnd i) e.toFun (retractionRep_rel i e)
      ((cylinderToChild i e).continuous.sumElim (i.comp e.invFun).continuous)⟩

def cylinderInclusion (i : C(A, B)) (e : A ≃ₕ X) :
    C(MappingCylinder i, DoubleCylinder i e) :=
  ⟨adjunctionCell (freeEnd i) e.toFun, continuous_adjunctionCell (freeEnd i) e.toFun⟩

def parentInclusion (i : C(A, B)) (e : A ≃ₕ X) : C(X, DoubleCylinder i e) :=
  ⟨adjunctionLower (i := freeEnd i) e.toFun, continuous_adjunctionLower (freeEnd i) e.toFun⟩

def childInclusion (i : C(A, B)) (e : A ≃ₕ X) : C(B, DoubleCylinder i e) :=
  (cylinderInclusion i e).comp (mappingCylinderOriginal i)

theorem retraction_cylinder (i : C(A, B)) (e : A ≃ₕ X) (p : MappingCylinder i) :
    retraction i e (cylinderInclusion i e p) = cylinderToChild i e p := rfl

theorem retraction_parent (i : C(A, B)) (e : A ≃ₕ X) (x : X) :
    retraction i e (parentInclusion i e x) = i (e.invFun x) := rfl

theorem retraction_child (i : C(A, B)) (e : A ≃ₕ X) (b : B) :
    retraction i e (childInclusion i e b) = b := rfl

theorem retraction_comp_child (i : C(A, B)) (e : A ≃ₕ X) :
    (retraction i e).comp (childInclusion i e) = ContinuousMap.id B := by
  ext b
  rfl

theorem child_injective (i : C(A, B)) (e : A ≃ₕ X) :
    Function.Injective (childInclusion i e) :=
  (show Function.LeftInverse (retraction i e) (childInclusion i e) from retraction_child i e).injective

theorem isEmbedding_child (i : C(A, B)) (e : A ≃ₕ X) :
    IsEmbedding (childInclusion i e) :=
  (show Function.LeftInverse (retraction i e) (childInclusion i e) from retraction_child i e).isEmbedding
    (retraction i e).continuous (childInclusion i e).continuous

end Poincare4D.DoubleCylinderRetraction
