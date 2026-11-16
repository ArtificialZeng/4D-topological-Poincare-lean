import GPLSanity
import GPLRegular
import GPLSupported
import GPLSupportedSanity
import GPLDisk
import GPLGlobalStatements
import GPLStable
import GPLGlobalLift
import GPLGlobalSanity
import GPLIncidence
import GPLPaste
import GPLTransport
import GPLUpdate
import GPLCarrier
import Lean

set_option autoImplicit false
open Poincare4D.GPL

-- All five accepted chart targets remain closed. The new global target is OPEN.
example : Nonempty (Global.Result Global.Sanity.problem 1) := ⟨Global.Sanity.result⟩
-- Kernel-check the exact frozen closed chart targets, without added hypotheses.
example : translationAvoidanceTarget := translationAvoidanceTarget_holds
example : freeLoopAvoidanceTarget := freeLoopAvoidanceTarget_holds
example : supportedAvoidanceTarget := supportedAvoidanceTarget_holds
example : loopAvoidanceTarget := loopAvoidanceTarget_holds
example : diskTransversalityTarget := diskTransversalityTarget_holds

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`GPLStatements, `GPLAvoidance, `GPLSanity, `GPLRegular, `GPLSupported, `GPLSupportedSanity, `GPLBump, `GPLDiskRegular, `GPLDisk,
    `GPLGlobalStatements, `GPLStable, `GPLGlobalLift, `GPLGlobalSanity,
    `GPLIncidence, `GPLPaste, `GPLTransport, `GPLUpdate, `GPLCarrier]
  let mut owned : Array Name := #[]
  let mut statements : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "EMPTY_MODULE {m}"
        owned := owned ++ names
        if m == `GPLStatements then statements := names
    unless found do throwError "MISSING_MODULE {m}"
  for m in env.header.moduleNames do
    if #[`CutoffIsotopyMain, `CutoffIsotopyRaw, `CutoffIsotopyTarget].contains m then
      throwError "FORBIDDEN_GP_B_IMPORT {m}"
  let ns := `Poincare4D.GPL
  let targets : Array Name := #[`translationAvoidanceTarget, `freeLoopAvoidanceTarget,
    `supportedAvoidanceTarget, `loopAvoidanceTarget, `diskTransversalityTarget]
  let openTargets : Array Name := #[]
  for t in targets do
    unless statements.contains (ns ++ t) do throwError "UNFROZEN_TARGET {t}"
    match env.find? (ns ++ t) with
    | some (.defnInfo v) => unless v.type.isProp do throwError "TARGET_NOT_PROP {t}"
    | _ => throwError "TARGET_NOT_DEFINITION {t}"
  let gt := `Poincare4D.GPL.Global.globalDiskTransversalityTarget
  match env.find? gt with
  | some (.defnInfo v) => unless v.type.isProp do throwError "GLOBAL_TARGET_NOT_PROP"
  | _ => throwError "GLOBAL_TARGET_NOT_DEFINITION"
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISALLOWED_OWNED {n}"
    if let .thmInfo v := ci then
      -- Prop-structure projections are generated theorems; audit their closures
      -- too, while excluding handwritten top-level theorem claims here.
      if statements.contains n && n.getPrefix == ns && !n.isInternalDetail then
        throwError "TOP_LEVEL_THEOREM_IN_STATEMENTS {n}"
      if let .const t _ := v.type then
        if openTargets.any (fun s => ns ++ s == t) || t == gt then
          throwError "UNREPORTED_OPEN_TARGET_PROOF {n}"
  -- Inspect types, values (including opaque proofs), constructors and recursor
  -- rules of EVERY imported owned declaration, including generated/private names.
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_PARTIAL_IN_CLOSURE {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "NONSTANDARD_AXIOM {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  logInfo m!"GPL5_ALL_OWNED_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axioms}"
  logInfo "GPL5: PASTE_TRANSPORT_AND_UPDATE_SUPPLIERS_PROVED; INCIDENCE_RESTATED; GLOBAL_TARGET_OPEN"
