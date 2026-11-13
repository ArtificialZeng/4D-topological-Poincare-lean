import PCJExactTypes2
import Lean

/-! Throwing audit of owned mathematical declarations and exact-type checks.
The audit metaprogram itself is outside the mathematical constant closure.
No theorem here inhabits the frozen junction target. -/
open Lean Elab Command

run_cmd do
  let check ← liftIO <| IO.Process.output {
    cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", "/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_parent_collar_junction/EVIDENCE2.sha256"],
    cwd := some "/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_parent_collar_junction" }
  unless check.exitCode == 0 do throwError "SOURCE_RECEIPT_INPUT_BINDING_FAILURE"
  let env := (← getEnv).setExporting false
  let checkOnly : Array Name := #[`PCJExactTypes, `PCJExactTypes2]
  let modules : Array Name := #[`PCJConsequences, `PCJCutoff, `PCJCutoffBounds, `PCJDepthControl2, `PCJDepthDeriv, `PCJDeriv, `PCJDomain, `PCJExactTypes, `PCJExactTypes2, `PCJIntegration2, `PCJJointTaylor2, `PCJLocalJet2, `PCJLocalSlice2, `PCJLocalSubstitution2, `PCJLocalUniform2, `PCJLowerBounds, `PCJLowerDisk, `PCJModel, `PCJModelPair, `PCJRegBounds, `PCJSmooth, `PCJStripBounds2, `PCJStripModel2, `PCJWeight2]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then
          unless checkOnly.contains m do throwError "EMPTY_OWNED_MODULE {m}"
          logInfo m!"CHECK_ONLY_EMPTY_MODULE {m}"
        owned := owned ++ names
    unless found do throwError "MISSING_OWNED_MODULE {m}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let target := `Poincare4D.ParentCollarLead.pcollA3JunctionTargetR2
  let some targetInfo := env.find? target | throwError "UNKNOWN_FROZEN_TARGET"
  match targetInfo with
  | .defnInfo _ => pure ()
  | _ => throwError "FROZEN_TARGET_CHANGED_KIND"
  let mut theorems : Nat := 0
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISALLOWED_OWNED_DECLARATION {n}"
    if ci.isTheorem then
      theorems := theorems + 1
      if ci.type == mkConst target then
        throwError "UNEXPECTED_TARGET_INHABITANT_REQUIRES_NEW_AUDIT {n}"
  let mut pending : Array Name := owned
  let mut seen : Std.HashSet Name := {}
  let mut ax : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_PARTIAL_CLOSURE_CONSTANT {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "NONSTANDARD_CLOSURE_AXIOM {n}"
        ax := ax.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  unless ax.size == 3 do throwError "EXPECTED_EXACTLY_STD3 {ax}"
  logInfo m!"PCJ_AUDIT2_PASS modules={modules.size} owned={owned.size} theorems={theorems} closure={seen.size} axioms={ax}"
  logInfo "FROZEN_JUNCTION_TARGET_OPEN; J0_PROVED; NEW_JET_TAYLOR_LOCAL_WEIGHT_CONTROLS_PROVED; TRANSFER2_THREE_STRIKES; ORIGINAL_THEOREM_INCOMPLETE"
