import Poincare4D.MappingCylinderHomotopy

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualMappingCylinderTransport
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
variable {A B X Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]

def map (a : A ≃ₜ B) (x : X ≃ₜ Y) (f : C(A,X)) (g : C(B,Y))
    (h : ∀ z, x (f z) = g (a z)) : C(MappingCylinder f,MappingCylinder g) :=
  mappingCylinderDesc f
    ((mappingCylinderProduct g).comp ⟨fun p => (a p.1,p.2),
      (a.continuous.comp continuous_fst).prodMk continuous_snd⟩)
    ((mappingCylinderOriginal g).comp ⟨x,x.continuous⟩)
    (fun z => (mappingCylinder_seam g (a z)).trans (congrArg (mappingCylinderOriginal g) (h z).symm))

theorem inverse_square (a : A ≃ₜ B) (x : X ≃ₜ Y) (f : C(A,X)) (g : C(B,Y))
    (h : ∀ z, x (f z) = g (a z)) : ∀ z, x.symm (g z) = f (a.symm z) := by
  intro z
  apply x.injective
  simpa using (h (a.symm z)).symm

/-- Transport of the actual mapping-cylinder quotient, preserving every time parameter. -/
def homeomorph (a : A ≃ₜ B) (x : X ≃ₜ Y) (f : C(A,X)) (g : C(B,Y))
    (h : ∀ z, x (f z) = g (a z)) : MappingCylinder f ≃ₜ MappingCylinder g where
  toFun := map a x f g h
  invFun := map a.symm x.symm g f (inverse_square a x f g h)
  left_inv := by
    intro z
    induction z using Quot.ind with
    | mk z =>
      cases z with
      | inl p =>
        change mappingCylinderProduct f (a.symm (a p.1),p.2) = mappingCylinderProduct f p
        simp
      | inr q =>
        change mappingCylinderOriginal f (x.symm (x q)) = mappingCylinderOriginal f q
        simp
  right_inv := by
    intro z
    induction z using Quot.ind with
    | mk z =>
      cases z with
      | inl p =>
        change mappingCylinderProduct g (a (a.symm p.1),p.2) = mappingCylinderProduct g p
        simp
      | inr q =>
        change mappingCylinderOriginal g (x (x.symm q)) = mappingCylinderOriginal g q
        simp
  continuous_toFun := (map a x f g h).continuous
  continuous_invFun := (map a.symm x.symm g f (inverse_square a x f g h)).continuous

@[simp] theorem homeomorph_original (a : A ≃ₜ B) (x : X ≃ₜ Y) (f : C(A,X)) (g : C(B,Y))
    (h : ∀ z, x (f z) = g (a z)) (z : X) :
    homeomorph a x f g h (mappingCylinderOriginal f z) = mappingCylinderOriginal g (x z) := rfl

@[simp] theorem homeomorph_product (a : A ≃ₜ B) (x : X ≃ₜ Y) (f : C(A,X)) (g : C(B,Y))
    (h : ∀ z, x (f z) = g (a z)) (p : A × I) :
    homeomorph a x f g h (mappingCylinderProduct f p) = mappingCylinderProduct g (a p.1,p.2) := rfl

@[simp] theorem homeomorph_symm_original (a : A ≃ₜ B) (x : X ≃ₜ Y) (f : C(A,X)) (g : C(B,Y))
    (h : ∀ z, x (f z) = g (a z)) (z : Y) :
    (homeomorph a x f g h).symm (mappingCylinderOriginal g z) = mappingCylinderOriginal f (x.symm z) := rfl

@[simp] theorem homeomorph_symm_product (a : A ≃ₜ B) (x : X ≃ₜ Y) (f : C(A,X)) (g : C(B,Y))
    (h : ∀ z, x (f z) = g (a z)) (p : B × I) :
    (homeomorph a x f g h).symm (mappingCylinderProduct g p) = mappingCylinderProduct f (a.symm p.1,p.2) := rfl

end Poincare4D.ActualMappingCylinderTransport
