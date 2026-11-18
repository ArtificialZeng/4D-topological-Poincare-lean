import B7ACanonicalUnary
import PlacementSuppliersR3
import SpinesR3Instances

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.B7A

open PlacementContractR3 (GeometricTower correctedCalibration)
open SmoothStageLead (unaryTree unarySeam)
open Thm51Rows34.R2 (BlockPin)

/-- A fully calibrated unary geometric tower with the constructed rounded atlas. -/
def unaryCanonicalTower : GeometricTower unaryTree 1 where
  nonterminal _ _ := Nat.zero_lt_one
  calibration := correctedCalibration
  spines := SpinesR3Assembly.finiteSpines unaryTree 1
  smoothStage := unaryCanonicalStage

/-- The actual unary tower has the original block presentations at every vertex. -/
theorem unaryCanonicalTower_blockPin : BlockPin unaryCanonicalTower := by
  intro d v
  exact SpinesR3Assembly.finiteSpines_block unaryTree 1 d v

/-- The frozen exact branch image and smoothness fields cannot both be supplied
for this inhabited pinned host. -/
theorem not_nonempty_subTower_unaryCanonicalTower :
    ¬ Nonempty (Row4Design.SubTower (m := 0) unaryCanonicalTower (seamRootPort unarySeam)) := by
  rintro ⟨W⟩
  exact unary_not_smoothEmbedding4_of_exact_branch_range W.tower.smoothStage W.into W.range_eq W.smooth

/-- The universal frozen B7a contract fails on the calibrated, pinned unary tower. -/
theorem not_subTowerTarget : ¬ Row4Design.subTowerTarget := by
  intro h
  exact not_nonempty_subTower_unaryCanonicalTower
    (h unaryTree 0 unaryCanonicalTower unaryCanonicalTower_blockPin (seamRootPort unarySeam))

end Poincare4D.B7A
