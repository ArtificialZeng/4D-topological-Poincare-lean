import H345MasterR4
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods : List Name := [
    `ActualOriginalSmoothSphereTubes, `ActualOriginalFiniteTubeGeometry,
    `ActualOriginalNormalFrameGeometry, `ActualContinuousNormalFrames,
    `SmoothNormalFrameFinal, `SmoothNormalFrameConsumer,
    `OriginalBoundaryOrientationMain,
    `IntegerFramingTarget, `WindingTwists, `BoundaryTwistStripTarget,
    `ActualBoundaryPsiOrient, `ActualBoundaryPsiTwistTorus,
    `TwistedFramingTarget, `OriginalResidualNormalTubeTarget,
    `R11FWindingGauge, `R11FH4FramingLeaf, `H345FramingR4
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
        | some (.defnInfo ci) =>
          let s := toString n
          if s.endsWith "Target" || s.endsWith "Leaf" || s.endsWith "Read" || s.endsWith "Gauge" then
            logInfo m!"  def {n} : {ci.type}"
        | _ => pure ()
