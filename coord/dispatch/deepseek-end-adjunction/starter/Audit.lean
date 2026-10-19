import EndAdjunctionUnion
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`EndAdjunctionStarter, `EndAdjunctionUnion]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count+1
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{axs}"
  if count < 15 then throwError "Expected at least fifteen owned declarations, found {count}"
  liftIO <| IO.println s!"COUNT\t{count}"

set_option pp.universes true in
#check @Poincare4D.EndAdjunctionStarter.endCellMap_face_iff
set_option pp.universes true in
#check @Poincare4D.EndAdjunctionStarter.endAdjunctionUnionHomeomorph
set_option pp.universes true in
#check @Poincare4D.EndAdjunctionStarter.endAdjunctionUnionHomeomorph_trace

#print axioms Poincare4D.EndAdjunctionStarter.endCellMap_face_iff
#print axioms Poincare4D.EndAdjunctionStarter.endAdjunctionUnionHomeomorph
