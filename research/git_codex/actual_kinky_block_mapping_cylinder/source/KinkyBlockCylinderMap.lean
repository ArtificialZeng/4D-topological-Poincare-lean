import KinkyBlockCylinderBoundary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualKinkyBlockMappingCylinder
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open ActualReembeddingContract
variable {n : ℕ}

theorem homotopy_one_actual (sign : Fin n → Bool) (x : Block sign) :
    FiniteKinkRetraction.homotopyFun sign (1,x) ∈ range (FiniteKinkCore.coreDisk sign) := by
  rw [FiniteKinkRetraction.range_coreDisk]
  exact FiniteKinkRetraction.homotopyFun_one_mem_core sign x

/-- The literal old endpoint projection, restricted to the actual positive boundary. -/
def blockProjection (sign : Fin n → Bool) : C(PositiveBoundary sign,ActualCore sign) where
  toFun b := ⟨FiniteKinkRetraction.homotopyFun sign (1,b.val),homotopy_one_actual sign b.val⟩
  continuous_toFun := ((FiniteKinkRetraction.continuous_homotopyFun sign).comp
    (continuous_const.prodMk continuous_subtype_val)).subtype_mk
    (fun b => homotopy_one_actual sign b.val)

def blockRay (sign : Fin n → Bool) : C(PositiveBoundary sign × I,Block sign) :=
  ⟨fun p => FiniteKinkRetraction.homotopyFun sign (unitInterval.symm p.2,p.1.val),
    (FiniteKinkRetraction.continuous_homotopyFun sign).comp
      ((unitInterval.continuous_symm.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst))⟩

@[simp] theorem blockRay_zero (sign : Fin n → Bool) (b : PositiveBoundary sign) :
    blockRay sign (b,0) = (blockProjection sign b).val := by
  simp [blockRay,blockProjection]

@[simp] theorem blockRay_one (sign : Fin n → Bool) (b : PositiveBoundary sign) :
    blockRay sign (b,1) = b.val := by
  simp [blockRay,FiniteKinkRetraction.homotopyFun_zero]

def blockRealization (sign : Fin n → Bool) : C(MappingCylinder (blockProjection sign),Block sign) :=
  mappingCylinderDesc (blockProjection sign) (blockRay sign)
    ⟨Subtype.val,continuous_subtype_val⟩ (blockRay_zero sign)

@[simp] theorem blockRealization_core (sign : Fin n → Bool) (c : ActualCore sign) :
    blockRealization sign (mappingCylinderOriginal (blockProjection sign) c) = c.val := rfl

@[simp] theorem blockRealization_product (sign : Fin n → Bool) (b : PositiveBoundary sign) (t : I) :
    blockRealization sign (mappingCylinderProduct (blockProjection sign) (b,t)) = blockRay sign (b,t) := rfl

@[simp] theorem blockRealization_freeEnd (sign : Fin n → Bool) (b : PositiveBoundary sign) :
    blockRealization sign (MappingCylinderHomotopy.freeEnd (blockProjection sign) b) = b.val :=
  blockRay_one sign b

end Poincare4D.ActualKinkyBlockMappingCylinder
