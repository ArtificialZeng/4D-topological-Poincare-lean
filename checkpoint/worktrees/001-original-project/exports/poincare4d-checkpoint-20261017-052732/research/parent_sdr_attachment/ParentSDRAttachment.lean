import Poincare4D.DoubleCylinderHomotopyEquiv
import DifferentialGeometry.Topology.Homotopy.DeformationRetract

/-! A genuine parent strong deformation retract descends through an actual
span double cylinder when the attaching map lands in its fixed subset.
The entire child cylinder stays fixed, including its original child points. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ParentSDRAttachment
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open DifferentialGeometry.Topology.Homotopy
universe u v w
variable {A : Type u} {B : Type v} {P : Type w}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace P]
variable {G : Set P}

def inclusion (G : Set P) : C(G,P) := ⟨Subtype.val,continuous_subtype_val⟩

private theorem retraction_inclusion (D : StrongDeformationRetract G) (y : G) :
    D.retraction (inclusion G y)=y := Subtype.ext (D.retraction_eq y.2)

private def forwardRep (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G)) :
    MappingCylinder i ⊕ P→Span i g :=
  Sum.elim (cell i g) ((lower i g).comp D.retraction)

private theorem forwardRep_rel (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G))
    (p q : MappingCylinder i ⊕ P)
    (h : adjunctionRel (freeEnd i) ((inclusion G).comp g) p q) :
    forwardRep D i g p=forwardRep D i g q := by
  have hs (a : A) : forwardRep D i g (Sum.inl (freeEnd i a))=
      forwardRep D i g (Sum.inr (inclusion G (g a))) := by
    change cell i g (freeEnd i a)=lower i g (D.retraction (inclusion G (g a)))
    rw [retraction_inclusion]
    exact seam i g a
  rcases h with ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact hs a
  · exact (hs a).symm

/-- The whole cylinder is unchanged and the parent is actually retracted. -/
def forward (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G)) :
    C(Span i ((inclusion G).comp g),Span i g) :=
  ⟨Quot.lift (forwardRep D i g) (forwardRep_rel D i g),
    continuous_adjunction_lift _ _ (forwardRep_rel D i g)
      ((cell i g).continuous.sumElim ((lower i g).comp D.retraction).continuous)⟩

private def backwardRep (i : C(A,B)) (g : C(A,G)) :
    MappingCylinder i ⊕ G→Span i ((inclusion G).comp g) :=
  Sum.elim (cell i ((inclusion G).comp g)) ((lower i ((inclusion G).comp g)).comp (inclusion G))

private theorem backwardRep_rel (i : C(A,B)) (g : C(A,G))
    (p q : MappingCylinder i ⊕ G) (h : adjunctionRel (freeEnd i) g p q) :
    backwardRep i g p=backwardRep i g q := by
  rcases h with ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact seam i ((inclusion G).comp g) a
  · exact (seam i ((inclusion G).comp g) a).symm

/-- The inverse keeps the whole cylinder and includes the smaller parent. -/
def backward (i : C(A,B)) (g : C(A,G)) :
    C(Span i g,Span i ((inclusion G).comp g)) :=
  ⟨Quot.lift (backwardRep i g) (backwardRep_rel i g),
    continuous_adjunction_lift _ _ (backwardRep_rel i g)
      ((cell i ((inclusion G).comp g)).continuous.sumElim
        (((lower i ((inclusion G).comp g)).comp (inclusion G)).continuous))⟩

@[simp] theorem forward_cell (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G))
    (x : MappingCylinder i) :
    forward D i g (cell i ((inclusion G).comp g) x)=cell i g x := rfl

@[simp] theorem forward_lower (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G)) (p : P) :
    forward D i g (lower i ((inclusion G).comp g) p)=lower i g (D.retraction p) := rfl

@[simp] theorem backward_cell (i : C(A,B)) (g : C(A,G)) (x : MappingCylinder i) :
    backward i g (cell i g x)=cell i ((inclusion G).comp g) x := rfl

@[simp] theorem backward_lower (i : C(A,B)) (g : C(A,G)) (y : G) :
    backward i g (lower i g y)=lower i ((inclusion G).comp g) (inclusion G y) := rfl

/-- This composite is literally the identity, not merely homotopic to it. -/
theorem forward_backward (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G)) (q : Span i g) :
    forward D i g (backward i g q)=q := by
  induction q using Quot.ind with
  | mk q=>
    cases q with
    | inl x=>rfl
    | inr y=>
      change lower i g (D.retraction (inclusion G y))=lower i g y
      rw [retraction_inclusion]

theorem forward_comp_backward (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G)) :
    (forward D i g).comp (backward i g)=ContinuousMap.id (Span i g) := by
  ext q
  exact forward_backward D i g q

private def motionRep (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G)) (t : I) :
    MappingCylinder i ⊕ P→Span i ((inclusion G).comp g) :=
  Sum.elim (cell i ((inclusion G).comp g))
    (fun p=>lower i ((inclusion G).comp g) (D.homotopy (t,p)))

private theorem motionRep_rel (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G))
    (t : I) (p q : MappingCylinder i ⊕ P)
    (h : adjunctionRel (freeEnd i) ((inclusion G).comp g) p q) :
    motionRep D i g t p=motionRep D i g t q := by
  have hs (a : A) : motionRep D i g t (Sum.inl (freeEnd i a))=
      motionRep D i g t (Sum.inr (inclusion G (g a))) := by
    change cell i ((inclusion G).comp g) (freeEnd i a)=
      lower i ((inclusion G).comp g) (D.homotopy (t,inclusion G (g a)))
    have hh : D.homotopy (t,inclusion G (g a))=inclusion G (g a) :=
      D.homotopy_fixed_on t (g a).2
    rw [hh]
    exact seam i ((inclusion G).comp g) a
  rcases h with ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact hs a
  · exact (hs a).symm

/-- The actual SDR moves the parent while the entire cylinder is stationary. -/
def homotopyFun (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G))
    (p : I×Span i ((inclusion G).comp g)) : Span i ((inclusion G).comp g) :=
  Quot.lift (motionRep D i g p.1) (motionRep_rel D i g p.1) p.2

/-- Joint continuity follows from the real time-product quotient map. -/
theorem continuous_homotopyFun (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G)) :
    Continuous (homotopyFun D i g) := by
  apply (isQuotientMap_adjunctionMk (freeEnd i) ((inclusion G).comp g)).continuous_lift_prod_right
  have he : (fun p : I×(MappingCylinder i⊕P)=>homotopyFun D i g
      (p.1,adjunctionMk (freeEnd i) ((inclusion G).comp g) p.2))=
      (Sum.elim
        (fun p : I×MappingCylinder i=>cell i ((inclusion G).comp g) p.2)
        (fun p : I×P=>lower i ((inclusion G).comp g) (D.homotopy p))) ∘
        Homeomorph.prodSumDistrib := by
    funext p
    rcases p with ⟨t,x|y⟩ <;> rfl
  rw [he]
  exact (((cell i ((inclusion G).comp g)).continuous.comp continuous_snd).sumElim
    ((lower i ((inclusion G).comp g)).continuous.comp D.homotopy.continuous)).comp
      Homeomorph.prodSumDistrib.continuous

@[simp] theorem homotopyFun_cell (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G))
    (t : I) (x : MappingCylinder i) :
    homotopyFun D i g (t,cell i ((inclusion G).comp g) x)=cell i ((inclusion G).comp g) x := rfl

@[simp] theorem homotopyFun_lower (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G))
    (t : I) (p : P) :
    homotopyFun D i g (t,lower i ((inclusion G).comp g) p)=
      lower i ((inclusion G).comp g) (D.homotopy (t,p)) := rfl

theorem homotopyFun_zero (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G))
    (q : Span i ((inclusion G).comp g)) : homotopyFun D i g (0,q)=q := by
  induction q using Quot.ind with
  | mk q=>
    cases q with
    | inl x=>rfl
    | inr p=>
      change lower i ((inclusion G).comp g) (D.homotopy (0,p))=lower i ((inclusion G).comp g) p
      rw [D.homotopy.apply_zero]
      rfl

theorem homotopyFun_one (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G))
    (q : Span i ((inclusion G).comp g)) :
    homotopyFun D i g (1,q)=backward i g (forward D i g q) := by
  induction q using Quot.ind with
  | mk q=>
    cases q with
    | inl x=>rfl
    | inr p=>
      change lower i ((inclusion G).comp g) (D.homotopy (1,p))=
        lower i ((inclusion G).comp g) (inclusion G (D.retraction p))
      rw [D.homotopy.apply_one]
      rfl

def returnHomotopy (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G)) :
    (ContinuousMap.id (Span i ((inclusion G).comp g))).Homotopy
      ((backward i g).comp (forward D i g)) where
  toFun:=homotopyFun D i g
  continuous_toFun:=continuous_homotopyFun D i g
  map_zero_left:=homotopyFun_zero D i g
  map_one_left:=homotopyFun_one D i g

@[simp] theorem returnHomotopy_cell (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G))
    (t : I) (x : MappingCylinder i) :
    returnHomotopy D i g (t,cell i ((inclusion G).comp g) x)=cell i ((inclusion G).comp g) x := rfl

@[simp] theorem returnHomotopy_lower (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G))
    (t : I) (p : P) :
    returnHomotopy D i g (t,lower i ((inclusion G).comp g) p)=
      lower i ((inclusion G).comp g) (D.homotopy (t,p)) := rfl

/-- Replacing the parent by its actual seam-fixed SDR subset preserves the
span homotopy type, relative to the whole actual child cylinder. -/
def spanEquiv (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G)) :
    Span i ((inclusion G).comp g)≃ₕSpan i g where
  toFun:=forward D i g
  invFun:=backward i g
  left_inv:=⟨(returnHomotopy D i g).symm⟩
  right_inv:=by
    rw [forward_comp_backward]

@[simp] theorem spanEquiv_cell (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G))
    (x : MappingCylinder i) :
    spanEquiv D i g (cell i ((inclusion G).comp g) x)=cell i g x := rfl

@[simp] theorem spanEquiv_symm_cell (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G))
    (x : MappingCylinder i) :
    (spanEquiv D i g).invFun (cell i g x)=cell i ((inclusion G).comp g) x := rfl

@[simp] theorem spanEquiv_parent (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G)) (p : P) :
    spanEquiv D i g (lower i ((inclusion G).comp g) p)=lower i g (D.retraction p) := rfl

@[simp] theorem spanEquiv_symm_parent (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G)) (y : G) :
    (spanEquiv D i g).invFun (lower i g y)=lower i ((inclusion G).comp g) (inclusion G y) := rfl

@[simp] theorem spanEquiv_child (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G)) (b : B) :
    spanEquiv D i g (cell i ((inclusion G).comp g) (mappingCylinderOriginal i b))=
      cell i g (mappingCylinderOriginal i b) := rfl

@[simp] theorem spanEquiv_symm_child (D : StrongDeformationRetract G) (i : C(A,B)) (g : C(A,G)) (b : B) :
    (spanEquiv D i g).invFun (cell i g (mappingCylinderOriginal i b))=
      cell i ((inclusion G).comp g) (mappingCylinderOriginal i b) := rfl
end Poincare4D.ParentSDRAttachment
