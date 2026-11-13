import PCSSmooth
import PCSOutside
import PCSPlugTopology
import PCSPlugParams
import PCSPlug
import Lean
open Lean Elab Command in
run_cmd do
  let check ← liftIO <| IO.Process.output {
    cmd := "/usr/bin/shasum", args := #["-a", "256", "-c",
      "/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_parent_collar_smooth/FROZEN_INPUTS.sha256"] }
  unless check.exitCode == 0 do throwError "Frozen inputs changed: {check.stdout} {check.stderr}"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`PCSSmoothRegularity, `PCSSmoothImplicit, `PCSInverse, `PCSSmooth, `PCSOutside, `PCSPlugTopology, `PCSPlugParams, `PCSPlug]
  let mut owned : Array Name := #[]
  let mut frozenOwned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "Empty owned module {m}"
        owned := owned ++ ns
        if m == `PCollStatements || m == `PCollStatementsR2 then frozenOwned := frozenOwned ++ ns
    unless found do throwError "Missing owned module {m}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut theorems : Nat := 0
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned declaration {n}"
    if ci.isTheorem then theorems := theorems + 1
  for n in frozenOwned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isTheorem then
      unless isStructure env n.getPrefix || isStructure env n.getPrefix.getPrefix || n.isInternalDetail do
        throwError "The frozen file contains a hand-written theorem {n}"
  -- full constant closure; unknown constants THROW
  let mut pending : Array Name := owned
  let mut seen : Std.HashSet Name := {}
  let mut ax : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial closure constant {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard closure axiom {n}"
        ax := ax.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  unless ax.size == 3 do throwError "Expected exactly the three standard axioms, found {ax}"
  let ns := `Poincare4D.ParentCollarLead
  let targets : Array (Name × Name) := #[
    (`pcollCornerSmoothTarget_holds, `pcollCornerSmoothTarget),
    (`pcollA3OutsideTarget_holds, `pcollA3OutsideTarget),
    (`pcollParentHalfTargetR2_holds, `pcollParentHalfTargetR2)]
  for (thm,tgt) in targets do
    match env.find? (ns ++ thm) with
    | some (.thmInfo v) =>
      unless v.type == mkConst (ns ++ tgt) do throwError "Target type mismatch: {thm}"
    | _ => throwError "Missing exact target theorem: {thm}"
  logInfo m!"PCS_AUDIT_PASS owned={owned.size} theorems={theorems} closure={seen.size} axioms={ax}"

example : Poincare4D.ParentCollarLead.pcollCornerSmoothTarget :=
  Poincare4D.ParentCollarLead.pcollCornerSmoothTarget_holds

example : Poincare4D.ParentCollarLead.pcollA3OutsideTarget :=
  Poincare4D.ParentCollarLead.pcollA3OutsideTarget_holds

example : Poincare4D.ParentCollarLead.pcollParentHalfTargetR2 :=
  Poincare4D.ParentCollarLead.pcollParentHalfTargetR2_holds
