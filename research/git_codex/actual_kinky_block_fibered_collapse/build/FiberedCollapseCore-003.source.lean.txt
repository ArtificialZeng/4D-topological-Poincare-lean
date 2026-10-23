import FiberedCollapseTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualKinkyBlockFiberedCollapse
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology ActualReembeddingContract
open ActualKinkyBlockMappingCylinder
open MappingCylinderHomotopy
variable {n : ℕ}

def cylinderEquiv (sign : Fin n → Bool) : MappingCylinder (blockProjection sign) ≃ₜ Block sign :=
  (blockPresentation sign).realization

@[simp] theorem cylinderEquiv_original (sign : Fin n → Bool) (c : ActualCore sign) :
    cylinderEquiv sign (mappingCylinderOriginal (blockProjection sign) c) = c.val := rfl

@[simp] theorem cylinderEquiv_product (sign : Fin n → Bool) (b : PositiveBoundary sign) (t : I) :
    cylinderEquiv sign (mappingCylinderProduct (blockProjection sign) (b,t)) =
      blockRay sign (b,t) := rfl

@[simp] theorem inverse_original (sign : Fin n → Bool) (c : ActualCore sign) :
    (cylinderEquiv sign).symm c.val = mappingCylinderOriginal (blockProjection sign) c :=
  by simpa only [cylinderEquiv_original] using
    (cylinderEquiv sign).symm_apply_apply (mappingCylinderOriginal (blockProjection sign) c)

@[simp] theorem inverse_ray (sign : Fin n → Bool) (b : PositiveBoundary sign) (t : I) :
    (cylinderEquiv sign).symm (blockRay sign (b,t)) =
      mappingCylinderProduct (blockProjection sign) (b,t) :=
  by simpa only [cylinderEquiv_product] using
    (cylinderEquiv sign).symm_apply_apply (mappingCylinderProduct (blockProjection sign) (b,t))

def fiberProjection (sign : Fin n → Bool) : C(Block sign, ActualCore sign) :=
  (mappingCylinderRetract (blockProjection sign)).comp ⟨(cylinderEquiv sign).symm, (cylinderEquiv sign).symm.continuous⟩

def collapse (sign : Fin n → Bool) : C(I × Block sign, Block sign) where
  toFun p := cylinderEquiv sign (contraction (blockProjection sign)
    (p.1,(cylinderEquiv sign).symm p.2))
  continuous_toFun := (cylinderEquiv sign).continuous.comp
    ((continuous_contraction (blockProjection sign)).comp
      (continuous_fst.prodMk ((cylinderEquiv sign).symm.continuous.comp continuous_snd)))

@[simp] theorem fiberProjection_core (sign : Fin n → Bool) (c : ActualCore sign) :
    fiberProjection sign c.val = c := by
  change mappingCylinderRetract _ ((cylinderEquiv sign).symm c.val) = c
  rw [inverse_original]
  rfl

@[simp] theorem fiberProjection_boundary (sign : Fin n → Bool) (b : PositiveBoundary sign) :
    fiberProjection sign b.val = blockProjection sign b := by
  rw [←blockRay_one sign b]
  change mappingCylinderRetract _ ((cylinderEquiv sign).symm (blockRay sign (b,1))) = _
  rw [inverse_ray]
  rfl

@[simp] theorem collapse_zero (sign : Fin n → Bool) (x : Block sign) : collapse sign (0,x) = x := by
  change cylinderEquiv sign (contraction _ (0,_)) = x
  rw [contraction_zero,(cylinderEquiv sign).apply_symm_apply]

@[simp] theorem collapse_one (sign : Fin n → Bool) (x : Block sign) :
    collapse sign (1,x) = (fiberProjection sign x).val := by
  change cylinderEquiv sign (contraction _ (1,_)) = _
  rw [contraction_one,cylinderEquiv_original]
  rfl

@[simp] theorem collapse_core (sign : Fin n → Bool) (t : I) (c : ActualCore sign) :
    collapse sign (t,c.val) = c.val := by
  change cylinderEquiv sign (contraction _ (t,(cylinderEquiv sign).symm c.val)) = _
  rw [inverse_original,contraction_original,cylinderEquiv_original]

theorem retract_contraction {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (f : C(A,X)) (t : I) (x : MappingCylinder f) :
    mappingCylinderRetract f (contraction f (t,x)) = mappingCylinderRetract f x := by
  induction x using Quot.ind with
  | mk x => cases x <;> rfl

theorem collapse_fiber (sign : Fin n → Bool) (t : I) (x : Block sign) :
    fiberProjection sign (collapse sign (t,x)) = fiberProjection sign x := by
  change mappingCylinderRetract _ ((cylinderEquiv sign).symm
    (cylinderEquiv sign (contraction _ (t,(cylinderEquiv sign).symm x)))) = _
  rw [(cylinderEquiv sign).symm_apply_apply,retract_contraction]
  rfl

theorem collapse_ray (sign : Fin n → Bool) (t : I) (b : PositiveBoundary sign) (s : I) :
    collapse sign (t,blockRay sign (b,s)) = blockRay sign (b,contractionTime t s) := by
  change cylinderEquiv sign (contraction _ (t,(cylinderEquiv sign).symm _)) = _
  rw [inverse_ray,contraction_product,cylinderEquiv_product]

end Poincare4D.ActualKinkyBlockFiberedCollapse
