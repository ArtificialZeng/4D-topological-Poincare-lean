import R34Row3R2
import Row3Output
import Row3LowNonterminal
import TorusOff
import SpinesR3Instances

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree)

theorem r2_spines_eq (T : LevelTree) (m : ℕ) :
    carriedSpines T m = SpinesR3Assembly.finiteSpines T m := rfl

theorem r2_secondMeridianNullTarget_holds : secondMeridianNullTarget := by
  intro T hT
  rw [← r2_spines_eq T 2]
  exact row3SecondMeridianNullTarget_holds T hT

theorem r2_lowSpinePi1Target_holds : lowSpinePi1Target := by
  intro T hT
  exact row3LowSpinePi1Target_holds T hT

theorem r2_torusOffTarget_holds : torusOffTarget := by
  intro T v k p
  rw [← r2_spines_eq T 2]
  exact Thm51Rows34.torusOffTarget_holds T v k p

theorem r2_row3OutputTarget_holds : row3OutputTarget := by
  intro T hT
  rw [← r2_spines_eq T 2]
  exact Thm51Rows34.row3OutputTarget_holds T hT

end Poincare4D.Thm51Rows34.R2
