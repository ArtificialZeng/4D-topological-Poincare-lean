import FixedSphereChartGeneratorTarget
import Lean
open Lean Elab Command
run_elab do
  let env ← getEnv
  let families : Array Name := #[`DifferentialGeometry.LocalDegree.sphereMapHomotopyOfFamily,`DifferentialGeometry.LocalDegree.sphereMapHomotopyOfFamily_apply,`DifferentialGeometry.LocalDegree.sphereMapHomotopyOfBoundary,`DifferentialGeometry.LocalDegree.sphereMapHomotopyOfBoundary_apply,`DifferentialGeometry.LocalDegree.euclideanLocalDegree_eq_of_boundaryHomotopy,`DifferentialGeometry.LocalDegree.isolatingRadius_sub_of_injOn,`DifferentialGeometry.LocalDegree.isolatedZero_sub_of_injOn,`DifferentialGeometry.LocalDegree.euclideanLocalDegree_sub_eq_of_mem_ball,`DifferentialGeometry.LocalDegree.sign_det_fderiv_eq_of_injOn,`DifferentialGeometry.LocalDegree.isLocallyConstant_euclideanLocalDegree_sub_of_injOn,`DifferentialGeometry.LocalDegree.euclideanLocalDegree_sub_eq_of_injOn,`_private.DifferentialGeometry.Topology.LocalDegree.BoundaryHomotopy,`_private.NativeThomBoundaryHomotopy]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    for family in families do
      if family.isPrefixOf name then
        throwError "Required absent reused source family already exists: {name}"
    count := count+1
  logInfo m!"EXACT_PRIMARY_ABSENCE_PASS {families.size} public/private/generated family prefixes over {count} constants"
