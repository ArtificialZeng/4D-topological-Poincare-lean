import R10FThreadingR41
import R10FH4Port
import RGCConsumerTheorems
import Lean

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace Poincare4D.R10F.R41

open Lean Elab Command

/- Both accepted paths and the revised path are checked through their proof
terms. Projection-only legacy adapters are outside these consumer paths. -/
run_cmd do
  let env := (← getEnv).setExporting false
  let old := `Poincare4D.PlacementContractR4.SourcePlacementR4
  let fourth := old ++ `four_spines
  let elimination := #[old ++ `rec, old ++ `recOn, old ++ `casesOn, old ++ `brecOn]
  let groups := #[`R10FLeaves, `R10FFrame, `R10FH4Port, `R10FCorrectedRequest,
    `R10FCorrectedLift, `R10FCorrectedFrame, `R10FCorrectedReturn, `RGCConsumers, `RGCConsumerTheorems,
    `R10FLiftR41, `R10FAssociationR41, `R10FFrameR41, `R10FThreadingR41]
  let mut work : Array Name := #[]
  for m in groups do
    let some idx := env.getModuleIdx? m | throwError "Missing consumer module {m}"
    let some modData := env.header.moduleData[idx.toNat]? |
      throwError "Missing module data for {m}"
    if modData.constNames.isEmpty then throwError "Empty consumer module {m}"
    work := work ++ modData.constNames
  let mut seen : Std.HashSet Name := {}
  while !work.isEmpty do
    let d := work.back!
    work := work.pop
    unless seen.contains d do
      if d == fourth then throwError "Consumer reads the old spine projection {d}"
      let some ci := env.find? d | throwError "Unresolved consumer {d}"
      seen := seen.insert d
      let vals := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      for e in vals.push ci.type do
        if (e.find? fun t => match t with
          | .proj name idx _ => name == old && idx == 8
          | _ => false).isSome then
          throwError "Consumer {d} reads the old spine field through a kernel projection"
        for dep in e.getUsedConstants do
          if elimination.contains dep then
            if d == old ++ `_sizeOf_1 then continue
            let some p := env.getProjectionFnInfo? d |
              throwError "Check structural elimination of the old source in {d}: {dep}"
            unless p.ctorName == old ++ `mk && p.i != 8 do
              throwError "Unexpected projection elimination in {d}: {dep}"
          else
            unless seen.contains dep do work := work.push dep
  logInfo m!"R10F_FOURTH_SPINE_NO_READER modules={groups.size} closure={seen.size}"

end Poincare4D.R10F.R41
