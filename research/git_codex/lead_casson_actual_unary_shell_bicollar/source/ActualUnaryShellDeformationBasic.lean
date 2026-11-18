import ActualUnaryShellOpenCover

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Function
open scoped unitInterval ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDesignDatum (InnerBoundaryParameters innerPeripheralBase)

structure ShellDeformation (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  inclusion : C(Y,X)
  retract : C(X,Y)
  motion : C(unitInterval × X,X)
  zero : ∀ x, motion (0,x) = x
  one : ∀ x, motion (1,x) = inclusion (retract x)
  retract_inclusion : ∀ y, retract (inclusion y) = y

namespace ShellDeformation
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (R : ShellDeformation X Y)

def track (x : X) : Path x (R.inclusion (R.retract x)) where
  toFun t := R.motion (t,x)
  continuous_toFun := R.motion.continuous.comp (continuous_id.prodMk continuous_const)
  source' := R.zero x
  target' := R.one x

def homotopy : (ContinuousMap.id X).Homotopy (R.inclusion.comp R.retract) where
  toContinuousMap := R.motion
  map_zero_left := R.zero
  map_one_left := R.one

def homotopyEquiv : X ≃ₕ Y where
  toFun := R.retract
  invFun := R.inclusion
  left_inv := ⟨R.homotopy.symm⟩
  right_inv := by
    rw [show R.retract.comp R.inclusion = ContinuousMap.id Y from
      ContinuousMap.ext R.retract_inclusion]

include R in
theorem pathConnectedSpace [PathConnectedSpace Y] : PathConnectedSpace X := by
  apply (pathConnectedSpace_iff X).mpr
  refine ⟨Nonempty.map R.inclusion inferInstance,?_⟩
  intro x y
  exact ⟨((R.track x).trans ((PathConnectedSpace.somePath (R.retract x) (R.retract y)).map
    R.inclusion.continuous)).trans (R.track y).symm⟩

end ShellDeformation

end Poincare4D.ActualFrontier
