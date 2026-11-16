import B2SSanity
import B2SBirthCore
import B2SBirthDerivative
import B2SBirthHessian
import B2SBirthIndex
import B2SBirthPatch
import B2SDiskCore
import B2SWorkerTargets
import Lean
set_option autoImplicit false

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`B2SData,`B2SLocalStatements,`B2SStatements,`B2SReduce,
    `B2SSanity,`B2SBirthCore,`B2SBirthDerivative,`B2SBirthHessian,`B2SBirthIndex,
    `B2SBirthPatch,`B2SDiskCore,`B2SWorkerTargets]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "B2S_EMPTY_MODULE {m}"
        owned := owned ++ ns
    unless found do throwError "B2S_MISSING_MODULE {m}"
  let rec codomain : Expr → Expr
    | .forallE _ _ b _ => codomain b
    | e => e
  for n in #[`B2S1,`B2S2,`B2S3,`B2S4,`B2S5Disk,`B2S5Extend,`B2S5,
      `B2S6,`B2S7,`B2S8Reverse,`B2S8Eliminate,`B2S8] do
    let full := `Poincare4D.B2S ++ n
    match env.find? full with
    | some (.defnInfo ci) =>
      unless (codomain ci.type).isProp do throwError "B2S_NOT_PROP_VALUED {full}"
    | _ => throwError "B2S_NOT_FROZEN_DEFINITION {full}"
  for n in owned do
    let some ci := env.find? n | throwError "B2S_UNKNOWN_OWNED {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "B2S_DISALLOWED_OWNED {n}"
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let dangling := `Poincare4D.ActualMarkedTubeRadiusTransport.radialTransportLaws
  let affected := `Poincare4D.ActualRelativeCancellationAssemblyProof.relativeCancellationAssemblyTarget_holds
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      if n == dangling || n == affected then throwError "B2S_AFFECTED_DEPENDENCY {n}"
      let some ci := env.find? n | throwError "B2S_UNKNOWN_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "B2S_UNSAFE_PARTIAL_IN_CLOSURE {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "B2S_NONSTANDARD_AXIOM {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then pending := pending ++ v.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v => for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  logInfo m!"B2S_ALL_OWNED_PASS MODULES {modules.size} OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axioms}"
  logInfo "B2S_TAINT_EXCLUSION_PASS; FUNDED PRODUCERS REMAIN OPEN; ORIGINAL THEOREM INCOMPLETE"
