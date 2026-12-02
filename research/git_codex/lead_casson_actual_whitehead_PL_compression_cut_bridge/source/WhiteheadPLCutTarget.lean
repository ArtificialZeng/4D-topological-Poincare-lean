import WhiteheadOuterCompression
import WhiteheadBoundaryNonseparation

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadPLCut
open Set Metric Topology DifferentialGeometry.Topology
open WhiteheadDiskCut (Disk BoundaryBicollar)
open ActualSignedRamifiedDesignBridge (Parameters)

def radiusOne (z : Disk) : closedDisk :=
  ⟨z.val / 2, mem_closedBall_zero_iff.mpr (by
    rw [norm_div,show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (div_le_iff₀ (by norm_num)).mpr (by simpa using mem_closedBall_zero_iff.mp z.property))⟩

def radiusTwo (z : closedDisk) : Disk :=
  ⟨2 * z.val, mem_closedBall_zero_iff.mpr (by
    rw [norm_mul,show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h := mem_closedBall_zero_iff.mp z.property
    linarith)⟩

/-- This changes only the source radius of the given compression disk. -/
def radiusOneHomeomorph : Disk ≃ₜ closedDisk where
  toFun := radiusOne
  invFun := radiusTwo
  left_inv z := Subtype.ext (by change 2 * (z.val / 2) = _; ring)
  right_inv z := Subtype.ext (by change 2 * z.val / 2 = _; ring)
  continuous_toFun := (continuous_subtype_val.div_const _).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

theorem radiusOne_boundary (z : Disk) :
    ‖(radiusOneHomeomorph z : ℂ)‖ = 1 ↔ WhiteheadDiskCut.diskBoundary z := by
  change ‖z.val / 2‖ = 1 ↔ ‖z.val‖ = 2
  rw [norm_div,show ‖(2 : ℂ)‖ = 2 by norm_num]
  constructor <;> intro h <;> linarith

def parentDisk {b : Bool} (d : C(closedDisk,prototypeExterior b)) : C(Disk,Parameters) :=
  ((parentDiskInclusion b).comp d).comp
    (⟨radiusOneHomeomorph,radiusOneHomeomorph.continuous⟩ : C(Disk,closedDisk))

theorem parentDisk_read {b : Bool} (d : C(closedDisk,prototypeExterior b)) (z : Disk) :
    parentDisk d z = (d (radiusOneHomeomorph z)).val := rfl

/-- The remaining supplier concerns the literal radius-two parametrization
of an exact disk returned with the original PL compression certificate. -/
def CompressionBicollarSupplier (b : Bool) (T : WhiteheadExteriorTriangulation b) : Prop :=
  ∀ d : C(closedDisk,prototypeExterior b), IsActualOuterCompression b T d →
    Nonempty (BoundaryBicollar (parentDisk d))

end Poincare4D.ActualDesignDatum.WhiteheadPLCut
