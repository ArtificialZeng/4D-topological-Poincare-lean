import Audit004
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`ClaspSpanningDisk, `ClaspFourIntersections, `ClaspIntersectionSigns, `ClaspAmbientOrientation, `ClaspZeroFraming, `Audit004]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  liftIO do
    for owner in env.header.moduleNames do IO.println s!"LOAD\t{owner}\t{← findOLean owner}"
  for (name, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[index.toNat]!
      if targets.contains owner then
        if info.isAxiom then throwError "Own axiom {name}"
        if info.isUnsafe || info.isPartial then throwError "Unsafe/partial declaration {name}"
        if (Lean.Compiler.getImplementedBy? env name).isSome then throwError "implemented_by {name}"
        let axioms ← collectAxioms name
        unless axioms.all allowed.contains do throwError "Disallowed axioms for {name}: {axioms}"
        count := count + 1
        liftIO <| IO.println s!"OWNED\t{owner}\t{name}\t{isPrivateName name}\t{name.isInternalDetail}\t{axioms}"
  if count == 0 then throwError "Empty target census"
  liftIO <| IO.println s!"TOTAL\t{count}"
#check Poincare4D.ClaspSpanning.intersection_iff
#check Poincare4D.ClaspSpanning.intersectionEquiv
#check Poincare4D.ClaspSpanning.spanningDisk_not_injective
#check Poincare4D.ClaspSpanning.actual_intersection_sign_sum_zero
#check Poincare4D.ClaspSpanning.outwardFrame_det
#check Poincare4D.ClaspSpanning.intersection_frames_agree
#print Poincare4D.ClaspSpanning.ZeroFraming
