import R34IntersectionDefs
open Poincare4D.Thm51Rows34.R2
-- Deliberately false orientation variant. The genuine determinant has sign +1.
example : intersectionSign firstPlaneImmersion secondPlaneImmersion 0 0 = -1 := by
  rw [coordinatePlaneSign]
  norm_num
