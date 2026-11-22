import I4DStage15Assembly
open Lean Meta Elab Command
open Poincare4D.H1.Handle.I4C
#print axioms Poincare4D.H1.Handle.I4C.i4Stage1ArchFree_holds
#print axioms Poincare4D.H1.Handle.I4C.i4Stage1ArchFree_connectedFrontierSide
#print axioms Poincare4D.H1.Handle.I4C.i4GeometryWR22_of_bandLeaf_stage2_R23
#check @Poincare4D.H1.Handle.I4C.i4Stage1ArchFree_holds
-- exact frozen type check
run_cmd liftTermElabM do
  let env ← getEnv
  let some ci := env.find? `Poincare4D.H1.Handle.I4C.i4Stage1ArchFree_holds | throwError "missing"
  let some fz := env.find? `Poincare4D.H1.Handle.I4C.I4Stage1ArchFree | throwError "missing def"
  -- expected: ∀ {P} [..] {U} (R), I4Stage1ArchFree R  -- compare against the def's binder telescope
  let exp ← forallTelescope fz.type fun xs _ => do
    mkForallFVars xs (mkAppN (mkConst fz.name (fz.levelParams.map mkLevelParam)) xs)
  unless ← isDefEq ci.type exp do throwError "type mismatch"
  unless ci.type == exp do logInfo "types defeq but not syntactically equal"
  logInfo m!"exact type OK: {ci.type}"
  -- forbidden constants in owned modules
  let mods := #[`I4DBandRelPi1, `I4DStage15Pick, `I4DStage15Run1, `I4DArchFreeStage15, `I4DStage15Assembly]
  let mut n : Nat := 0
  for i in [0:env.header.moduleNames.size] do
    if mods.contains env.header.moduleNames[i]! then
      for nm in env.header.moduleData[i]!.constNames do
        n := n + 1
        let s := nm.toString
        if (s.splitOn "_unsafe_rec").length > 1 then throwError m!"bad {nm}"
        if let some c := env.find? nm then
          if c.isUnsafe || c.isPartial then throwError m!"unsafe/partial {nm}"
          if let some v := c.value? then
            if v.getUsedConstants.any (fun k => k == ``WellFounded.fix || k == ``sorryAx) then throwError m!"WF/sorry {nm}"
  logInfo m!"owned constants checked: {n}"
