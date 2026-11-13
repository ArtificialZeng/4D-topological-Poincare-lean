import BetaSphereBridge
import BetaSphereUniform
import BetaRecognitionAdapter
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.BetaSphereBridge
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let modules : Array Name := #[`BetaSphereBridgeTarget,`BetaCompactCore,
    `BetaControlledPaste,`BetaSphereBridge,`BetaSphereUniform,`BetaRecognitionAdapter]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        owned := owned ++ ns
        liftIO <| IO.println s!"OWNED {m} {ns.size}"
    unless found do throwError "Missing owned module {m}"
  for n in owned do
    let some ci := env.find? n | throwError "Unknown owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed implementation {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
  for (p,t) in #[(N ++ `compactCoreBridge_holds,N ++ `compactCoreBridgeTarget),
      (N ++ `sphereUniform_holds,N ++ `sphereUniformTarget)] do
    let some ci := env.find? p | throwError "Unknown proof {p}"
    let levels := ci.levelParams.map Level.param
    unless ci.type == mkConst t levels do throwError "Not exact frozen type {p}: {ci.type}"
    unless owned.contains p do throwError "Missing owned proof {p}"
    let some idx := env.getModuleIdxFor? t | throwError "Unknown target origin {t}"
    unless env.header.moduleNames[idx.toNat]! == `BetaSphereBridgeTarget do
      throwError "Wrong target origin {t}"
  let some adapter := env.find? (N ++ `beta_recognition_of_compact_core)
    | throwError "Missing literal beta adapter"
  unless adapter.type.getUsedConstants.contains `Poincare4D.ActualBetaDesign.actualBetaRecognitionTarget do
    throwError "Adapter does not conclude frozen actual beta recognition"
  let some (.thmInfo adapterBody) := env.find? (N ++ `beta_recognition_of_compact_core)
    | throwError "Adapter is not a theorem"
  unless adapterBody.value.getUsedConstants.contains (N ++ `compactCoreBridge_holds) do
    throwError "Adapter does not consume proved bridge"
  -- Every constant reference in BOTH types and values is resolved explicitly.
  -- collectAxioms is supplementary: it silently tolerates unknown names.
  let walk (roots : Array Name) : CommandElabM Nat := do
    let mut todo := roots
    let mut seen : Std.HashSet Name := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      let some ci := env.find? n | throwError "UNKNOWN CONSTANT IN CLOSURE: {n}"
      seen := seen.insert n
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard closure axiom {n}"
      let deps := ci.type.getUsedConstants
      todo := todo ++ deps.filter (fun k => !seen.contains k)
      let body := match ci with
        | .thmInfo v => v.value.getUsedConstants
        | .defnInfo v => v.value.getUsedConstants
        | .opaqueInfo v => v.value.getUsedConstants
        | _ => #[]
      todo := todo ++ body.filter (fun k => !seen.contains k)
    return seen.size
  let mut rejected := false
  try
    let _ ← walk #[`BetaSphereBridge_Audit_UnknownSentinel]
  catch _ => rejected := true
  unless rejected do throwError "Unknown-constant negative control failed"
  liftIO <| IO.println "UNKNOWN_CONSTANT_NEGATIVE_CONTROL_PASS"
  let total ← walk owned
  liftIO <| IO.println s!"ALL_OWNED_CLOSURE {total}"
  for r in #[N ++ `compactCoreBridge_holds,N ++ `sphereUniform_holds,
      N ++ `beta_control_uniform,N ++ `compact_core_relative,N ++ `splice_relative,N ++ `beta_recognition_of_compact_core] do
    let n ← walk #[r]
    liftIO <| IO.println s!"ROOT_CLOSURE {r} {n}"
  let scope := "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_beta_sphere_bridge"
  let actual ← liftIO <| Lean.findOLean `BetaSphereBridgeTarget
  let expected := scope ++ "/dev/probe/objs/BetaSphereBridgeTarget.olean"
  unless actual.toString == expected do throwError "Wrong target object path: {actual}"
  for (p,hash) in #[(scope ++ "/source/BetaSphereBridgeTarget.lean","c0d21c2d738720557a48916ee28f69aae3342fd8ccad11a16e8cc8b13e7509a9"),
      (expected,"a91619d71985d07f39ef560e72c27a06d3112f51d926ec43e7eed2811da791ba")] do
    let o ← liftIO <| IO.Process.output {cmd := "/usr/bin/shasum",args := #["-a","256",p]}
    unless o.exitCode == 0 && o.stdout.startsWith (hash ++ " ") do
      throwError "Frozen source/object mismatch: {p}"
  liftIO <| IO.println s!"Lean {Lean.versionString}; OWNED_TOTAL {owned.size}"
  liftIO <| IO.println "EXACT_TYPES_FROZEN_HASHES_SAFE_STD3_EXPLICIT_CLOSURE_PASS"

#print axioms Poincare4D.BetaSphereBridge.compactCoreBridge_holds
#print axioms Poincare4D.BetaSphereBridge.sphereUniform_holds
#print axioms Poincare4D.BetaSphereBridge.beta_control_uniform

#print axioms Poincare4D.BetaSphereBridge.beta_recognition_of_compact_core
