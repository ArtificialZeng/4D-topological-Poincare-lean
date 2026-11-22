import H345MasterR4
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods : List Name := [
    `FiniteSelfTransversalityFinal, `FiniteSelfTransversalityConsumer,
    `ContinuousSelfTransversality, `ContinuousSelfTransversalityConsumer,
    `FiniteTripleExclusionFinal, `ControlledTripleCore, `ProtectedCrossingTripleCore,
    `OriginalImmersionCapPairMain, `OriginalTransverseCapMain,
    `OriginalMixedTripleCapMain, `OriginalOpposingTripleMain, `OriginalOpposingTripleCapMain,
    `CapPairingIncidence, `CapPairingCore
  ]
  for m in mods do
    match env.getModuleIdx? m with
    | none => logInfo m!"MISSING_MOD {m}"
    | some idx =>
      let md := env.header.moduleData[idx.toNat]!
      logInfo m!"=== MOD {m} ({md.constNames.size} consts) ==="
      for n in md.constNames do
        if n.isInternal then continue
        match env.find? n with
        | some (.thmInfo ci) => logInfo m!"  thm {n} : {ci.type}"
        | _ => pure ()
