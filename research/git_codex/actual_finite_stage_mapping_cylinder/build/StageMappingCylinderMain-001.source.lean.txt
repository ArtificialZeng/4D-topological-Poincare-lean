import StageRayNegative
import StageRayAway
import StagePositiveInjection
import StageMappingCylinderRaw

/-! The full original finite-stage topological mapping cylinder, for all T,N.
All ray geometry is produced internally on the original quotient and spine.
This does not assert smooth/Kirby compatibility, infinite Casson or DET. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageMappingCylinder
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualFiniteStageRays

/-- No geometric-success input: every field has its original producer. -/
def actualStageRayData (T : LevelTree) (N : ℕ) : StageRayData T N where
  projection := actualProjection T N
  ray := actualRay T N
  zero := actualRay_zero T N
  one := actualRay_one T N
  positive_injective := ActualStagePositiveInjectionProof.stagePositiveInjectionTarget_holds T N
  positive_away := actualRay_away T N
  positive_cover := actualRay_cover T N
  corner_eq := ActualStageNegativeCornerProof.corner_eq T N
  projection_edge := actualProjection_edge T N
  negative_range := actualRay_negative_range T N

/-- The unchanged full frozen target, with no successor/ray/MC hypothesis. -/
theorem finiteStageMappingCylinderTarget_holds : finiteStageMappingCylinderTarget :=
  fun T N => ⟨(actualStageRayData T N).presentation⟩

example (T : LevelTree) (N : ℕ) : Nonempty (StageMappingCylinderPresentation T N) :=
  exactRaw finiteStageMappingCylinderTarget_holds T N

end Poincare4D.ActualFiniteStageMappingCylinder

#print axioms Poincare4D.ActualFiniteStageMappingCylinder.finiteStageMappingCylinderTarget_holds
