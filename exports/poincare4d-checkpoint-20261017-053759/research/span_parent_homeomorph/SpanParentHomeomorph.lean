import Poincare4D.DoubleCylinderHomotopyEquiv
import Mathlib.Topology.Homeomorph.Quotient

/-! Transporting the actual parent through a homeomorphism preserves the
literal span quotient and every point of the entire child mapping cylinder. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SpanParentHomeomorph
open Topology ContinuousMap
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
universe u v w z
variable {A : Type u} {B : Type v} {P : Type w} {Q : Type z}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace P] [TopologicalSpace Q]

def homeomorph (i : C(A,B)) (f : C(A,P)) (e : P ≃ₜ Q) :
    Span i f ≃ₜ Span i ((e : C(P,Q)).comp f) :=
  Homeomorph.Quot.congr ((Homeomorph.refl (MappingCylinder i)).sumCongr e)
    (fun x y => by
      cases x <;> cases y <;>
        simp [adjunctionRel, Homeomorph.sumCongr, e.injective.eq_iff])

@[simp] theorem homeomorph_cell (i : C(A,B)) (f : C(A,P)) (e : P ≃ₜ Q)
    (x : MappingCylinder i) :
    homeomorph i f e (cell i f x)=cell i ((e : C(P,Q)).comp f) x := rfl

@[simp] theorem homeomorph_lower (i : C(A,B)) (f : C(A,P)) (e : P ≃ₜ Q) (p : P) :
    homeomorph i f e (lower i f p)=lower i ((e : C(P,Q)).comp f) (e p) := rfl

@[simp] theorem homeomorph_symm_cell (i : C(A,B)) (f : C(A,P)) (e : P ≃ₜ Q)
    (x : MappingCylinder i) :
    (homeomorph i f e).symm (cell i ((e : C(P,Q)).comp f) x)=cell i f x := rfl

@[simp] theorem homeomorph_symm_lower (i : C(A,B)) (f : C(A,P)) (e : P ≃ₜ Q) (q : Q) :
    (homeomorph i f e).symm (lower i ((e : C(P,Q)).comp f) q)=lower i f (e.symm q) := rfl

@[simp] theorem homeomorph_child (i : C(A,B)) (f : C(A,P)) (e : P ≃ₜ Q) (b : B) :
    homeomorph i f e (cell i f (mappingCylinderOriginal i b))=
      cell i ((e : C(P,Q)).comp f) (mappingCylinderOriginal i b) := rfl

@[simp] theorem homeomorph_symm_child (i : C(A,B)) (f : C(A,P)) (e : P ≃ₜ Q) (b : B) :
    (homeomorph i f e).symm
      (cell i ((e : C(P,Q)).comp f) (mappingCylinderOriginal i b))=
      cell i f (mappingCylinderOriginal i b) := rfl

end Poincare4D.SpanParentHomeomorph
