import Poincare4D.JointRetracing
import Poincare4D.ParametricAdjunction

/-! Homotopic parent attaching maps give actual double mapping cylinders with the
same relative homotopy type. The original child B and entire parent P are fixed
pointwise by both maps and by both inverse homotopies. No attaching map is
assumed to be a homotopy equivalence or an embedding. -/
noncomputable section
namespace Poincare4D.HomotopicParentAttachment
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv

variable {A B P : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace P]

def child (i : C(A,B)) (f : C(A,P)) : C(B,Span i f) :=
  (cell i f).comp (mappingCylinderOriginal i)

def childBoundary (i : C(A,B)) (f : C(A,P)) : C(A,Span i f) :=
  (child i f).comp i

def cylinder (i : C(A,B)) (f : C(A,P)) :
    (childBoundary i f).Homotopy ((lower i f).comp f) where
  toFun := fun p => cell i f (mappingCylinderProduct i (p.2,p.1))
  continuous_toFun := (cell i f).continuous.comp
    ((mappingCylinderProduct i).continuous.comp (continuous_snd.prodMk continuous_fst))
  map_zero_left a := by change cell i f (mappingCylinderProduct i (a,0)) = _; rw [mappingCylinder_seam]; rfl
  map_one_left a := seam i f a

def parentHomotopy (i : C(A,B)) (f : C(A,P)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) :
    ((lower i f).comp f0).Homotopy ((lower i f).comp f1) :=
  (Homotopy.refl (lower i f)).comp H

theorem parentHomotopy_symm (i : C(A,B)) (f : C(A,P)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) :
    parentHomotopy i f H.symm = (parentHomotopy i f H).symm := rfl

def cylinderMap (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) :
    C(MappingCylinder i,Span i f1) :=
  mappingCylinderDesc i
    ⟨fun p => ((cylinder i f1).trans (parentHomotopy i f1 H).symm) (p.2,p.1),
      ((cylinder i f1).trans (parentHomotopy i f1 H).symm).continuous.comp
        (continuous_snd.prodMk continuous_fst)⟩
    (child i f1) (fun a => by
      change ((cylinder i f1).trans (parentHomotopy i f1 H).symm) (0,a) = _
      rw [Homotopy.apply_zero]
      rfl)

theorem cylinderMap_original (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) (b : B) :
    cylinderMap i H (mappingCylinderOriginal i b) = child i f1 b := rfl

theorem cylinderMap_product (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) (a : A) (t : I) :
    cylinderMap i H (mappingCylinderProduct i (a,t)) =
      ((cylinder i f1).trans (parentHomotopy i f1 H).symm) (t,a) := rfl

theorem cylinderMap_freeEnd (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) (a : A) :
    cylinderMap i H (freeEnd i a) = lower i f1 (f0 a) := by
  change ((cylinder i f1).trans (parentHomotopy i f1 H).symm) (1,a) = _
  rw [Homotopy.apply_one]
  rfl

def mapRep (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) :
    MappingCylinder i ⊕ P → Span i f1 := Sum.elim (cylinderMap i H) (lower i f1)

theorem mapRep_rel (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1)
    (p q : MappingCylinder i ⊕ P) (h : adjunctionRel (freeEnd i) f0 p q) :
    mapRep i H p = mapRep i H q := by
  rcases h with ⟨a, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact cylinderMap_freeEnd i H a
  · exact (cylinderMap_freeEnd i H a).symm

def map (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) : C(Span i f0,Span i f1) :=
  ⟨Quot.lift (mapRep i H) (mapRep_rel i H),
    continuous_adjunction_lift (freeEnd i) f0 (mapRep_rel i H)
      ((cylinderMap i H).continuous.sumElim (lower i f1).continuous)⟩

theorem map_cell (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) (q : MappingCylinder i) :
    map i H (cell i f0 q) = cylinderMap i H q := rfl

theorem map_lower (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) (p : P) :
    map i H (lower i f0 p) = lower i f1 p := rfl

theorem map_child (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) (b : B) :
    map i H (child i f0 b) = child i f1 b := rfl

theorem map_product (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) (a : A) (t : I) :
    map i H (cell i f0 (mappingCylinderProduct i (a,t))) =
      ((cylinder i f1).trans (parentHomotopy i f1 H).symm) (t,a) := rfl

/-- The actual composite traverses the cylinder, the parent homotopy, then
its reverse, with all A-parameters retained. -/
theorem composite_product (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) (a : A) (t : I) :
    map i H.symm (map i H (cell i f0 (mappingCylinderProduct i (a,t)))) =
      (((cylinder i f0).trans (parentHomotopy i f0 H)).trans (parentHomotopy i f0 H).symm) (t,a) := by
  rw [map_product, Homotopy.trans_apply, Homotopy.trans_apply]
  split_ifs with h
  · change map i H.symm (cell i f1 (mappingCylinderProduct i (a,_))) = _
    rw [map_product]
    rw [parentHomotopy_symm, Homotopy.symm_symm]
  · change map i H.symm (lower i f1 (H (unitInterval.symm _,a))) = _
    rw [map_lower]
    rfl



def returnProduct (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) :
    C(I × (A × I),Span i f0) :=
  ⟨fun p => JointRetracing.cancellation (cylinder i f0) (parentHomotopy i f0 H) (p.1,(p.2.2,p.2.1)),
    (JointRetracing.cancellation (cylinder i f0) (parentHomotopy i f0 H)).continuous.comp
      (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk
        (continuous_fst.comp continuous_snd)))⟩

def returnChild (i : C(A,B)) (f : C(A,P)) : C(I × B,Span i f) :=
  (child i f).comp ⟨Prod.snd,continuous_snd⟩

theorem returnProduct_zeroEnd (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) (u : I) (a : A) :
    returnProduct i H (u,(a,0)) = returnChild i f0 (u,i a) :=
  JointRetracing.cancellation_zero (cylinder i f0) (parentHomotopy i f0 H) u a

def returnCylinder (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) :
    C(I × MappingCylinder i,Span i f0) :=
  ParametricAdjunction.desc (fun a : A => (a,(0:I))) i
    (returnProduct i H) (returnChild i f0) (returnProduct_zeroEnd i H)

theorem returnCylinder_product (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1)
    (u : I) (a : A) (t : I) :
    returnCylinder i H (u,mappingCylinderProduct i (a,t)) =
      JointRetracing.cancellation (cylinder i f0) (parentHomotopy i f0 H) (u,(t,a)) := rfl

theorem returnCylinder_original (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1)
    (u : I) (b : B) :
    returnCylinder i H (u,mappingCylinderOriginal i b) = child i f0 b := rfl

theorem returnCylinder_freeEnd (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1)
    (u : I) (a : A) : returnCylinder i H (u,freeEnd i a) = lower i f0 (f0 a) :=
  JointRetracing.cancellation_one (cylinder i f0) (parentHomotopy i f0 H) u a

theorem returnCylinder_zero (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1)
    (q : MappingCylinder i) :
    returnCylinder i H (0,q) = map i H.symm (map i H (cell i f0 q)) := by
  induction q using Quot.ind with
  | mk q =>
    cases q with
    | inl q =>
      rw [show (Quot.mk _ (Sum.inl q) : MappingCylinder i) = mappingCylinderProduct i q from rfl]
      rcases q with ⟨a,t⟩
      rw [returnCylinder_product, (JointRetracing.cancellation (cylinder i f0) (parentHomotopy i f0 H)).apply_zero]
      exact (composite_product i H a t).symm
    | inr b => rfl

theorem returnCylinder_one (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1)
    (q : MappingCylinder i) : returnCylinder i H (1,q) = cell i f0 q := by
  induction q using Quot.ind with
  | mk q =>
    cases q with
    | inl q =>
      change JointRetracing.cancellation (cylinder i f0) (parentHomotopy i f0 H) (1,(q.2,q.1)) = _
      rw [(JointRetracing.cancellation (cylinder i f0) (parentHomotopy i f0 H)).apply_one]
      rfl
    | inr b => rfl

def returnParent (i : C(A,B)) (f : C(A,P)) : C(I × P,Span i f) :=
  (lower i f).comp ⟨Prod.snd,continuous_snd⟩

def returnMap (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) :
    C(I × Span i f0,Span i f0) :=
  ParametricAdjunction.desc (freeEnd i) f0 (returnCylinder i H) (returnParent i f0)
    (returnCylinder_freeEnd i H)

theorem returnMap_cell (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1)
    (u : I) (q : MappingCylinder i) :
    returnMap i H (u,cell i f0 q) = returnCylinder i H (u,q) := rfl

theorem returnMap_lower (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1)
    (u : I) (p : P) : returnMap i H (u,lower i f0 p) = lower i f0 p := rfl

theorem returnMap_child (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1)
    (u : I) (b : B) : returnMap i H (u,child i f0 b) = child i f0 b := rfl

theorem returnMap_zero (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1)
    (q : Span i f0) : returnMap i H (0,q) = map i H.symm (map i H q) := by
  induction q using Quot.ind with
  | mk q =>
    cases q with
    | inl q => exact returnCylinder_zero i H q
    | inr p => rfl

theorem returnMap_one (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1)
    (q : Span i f0) : returnMap i H (1,q) = q := by
  induction q using Quot.ind with
  | mk q =>
    cases q with
    | inl q => exact returnCylinder_one i H q
    | inr p => rfl

/-- The return homotopy fixes every point in the original B and P branches. -/
def returnHomotopy (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) :
    ((map i H.symm).comp (map i H)).HomotopyRel (ContinuousMap.id (Span i f0))
      (Set.range (child i f0) ∪ Set.range (lower i f0)) where
  toContinuousMap := returnMap i H
  map_zero_left := returnMap_zero i H
  map_one_left := returnMap_one i H
  prop' u q hq := by
    change returnMap i H (u,q) = map i H.symm (map i H q)
    rcases hq with ⟨b,rfl⟩ | ⟨p,rfl⟩ <;> rfl

/-- Actual relative homotopy invariance of the parent attaching map. -/
def spanEquiv (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) : Span i f0 ≃ₕ Span i f1 where
  toFun := map i H
  invFun := map i H.symm
  left_inv := ⟨(returnHomotopy i H).toHomotopy⟩
  right_inv := by
    have h := (returnHomotopy i H.symm).toHomotopy
    rw [Homotopy.symm_symm] at h
    exact ⟨h⟩

theorem spanEquiv_child (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) (b : B) :
    spanEquiv i H (child i f0 b) = child i f1 b := rfl

theorem spanEquiv_parent (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) (p : P) :
    spanEquiv i H (lower i f0 p) = lower i f1 p := rfl

theorem spanEquiv_symm_child (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) (b : B) :
    (spanEquiv i H).symm (child i f1 b) = child i f0 b := rfl

theorem spanEquiv_symm_parent (i : C(A,B)) {f0 f1 : C(A,P)} (H : f0.Homotopy f1) (p : P) :
    (spanEquiv i H).symm (lower i f1 p) = lower i f0 p := rfl

end Poincare4D.HomotopicParentAttachment
