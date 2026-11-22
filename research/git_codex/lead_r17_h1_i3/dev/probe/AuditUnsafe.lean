import Lean
import I3VAttack
import I3VRestrict
import I3VDegenerateCut
import I3VSplitTail
import I3VDetector
import I3VRefuteCaseB
import I3VRefute
import I3VBoundaryCutR2
import I3VReductionR2
import I3VHalfSubtractTail
import I3VHalfSubtractSide
import I3VHalfSubtractRebase
import I3VTwoMoveAttachHelper
import I3VTwoMoveAttachSlide
import I3VTwoMoveAttachPi1
import I3VTwoMoveAttachRebase
import I3VHalfPatchLeaf
import I3VHalfUpdateReduce

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let mut count := 0
  for (n, info) in env.constants.map₁.toList do
    if n.toString.startsWith "Poincare4D.H1.Handle.I3V." then
      count := count + 1
      if info.isUnsafe || (n.toString.splitOn "_unsafe_rec").length > 1 then
        bad := bad.push n
  IO.println s!"I3V_CONSTANTS={count} UNSAFE_OR_UNSAFE_REC={bad.size}"
  for b in bad do
    IO.println s!"BAD: {b}"
