import Lean
import I3WCocoreRetract
import I3WTraceRetract
import I3WAttackPatch
import I3WAttackR2
import I3WReductionR3
import I3WCarrierCap
import I3WIsolatedHalf
import I3WContourObstacles
import I3WOuterSideAux
import I3WOuterSide
import I3WSharpMove1
import I3WShiftArith
import I3WCoreRetract

open Lean

#eval show MetaM Unit from do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let mut count : Nat := 0
  for (n, ci) in env.constants.map₁.toList do
    let s := n.toString
    if s.startsWith "Poincare4D.H1.Handle.I3W." then
      count := count + 1
      if s.endsWith "_unsafe_rec" || ci.isUnsafe then
        bad := bad.push n
  IO.println s!"I3W_CONSTANTS={count} BAD_CONSTANTS={bad.size} BAD={bad}"
  if bad.size > 0 then
    throwError s!"Found unsafe/_unsafe_rec constants: {bad}"
