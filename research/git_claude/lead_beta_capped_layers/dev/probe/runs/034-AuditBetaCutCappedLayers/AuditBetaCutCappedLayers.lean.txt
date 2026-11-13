import BetaCutCappedLayersProof
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.BetaCappedLayers
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let modules : Array Name := #[`CappedLayersTarget,`RoundBands,`BandPreservation,`BetaCutCapTransport,`BetaCutCappedLayersProof]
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
      throwError "Disallowed owned implementation {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
  -- exact frozen types and origin
  for (proof,target) in #[(N ++ `cappedLayers_holds,N ++ `cappedLayersTarget),
      (N ++ `actualBetaRecognitionFromControl_holds,N ++ `actualBetaRecognitionFromControlTarget)] do
    let some (.thmInfo ci) := env.find? proof | throwError "Missing theorem {proof}"
    unless ci.type == mkConst target do throwError "Not exact frozen type {proof}"
    let some idx := env.getModuleIdxFor? target | throwError "Missing target origin"
    unless env.header.moduleNames[idx.toNat]! == `CappedLayersTarget do
      throwError "Incorrect target origin {target}"
  -- frozen statements mention exactly the consumed objects
  let checkDef (n : Name) (deps : Array Name) : CommandElabM Unit := do
    let some (.defnInfo ci) := env.find? n | throwError "Missing def {n}"
    for d in deps do
      unless ci.value.getUsedConstants.contains d do throwError "Frozen {n} lacks {d}"
  checkDef (N ++ `cappedLayersTarget) #[`Poincare4D.BetaLocalization.InteriorLayers,
    `Poincare4D.BetaLocalization.InteriorConditions,`Poincare4D.ActualBetaDesign.betaSphereControlTarget,
    `Poincare4D.ActualBetaDesign.realizedBetaMap,`Poincare4D.ActualBetaDesign.BetaPresentation.Interior,
    `Poincare4D.ActualBetaDesign.BetaPresentation.collar]
  checkDef (N ++ `actualBetaRecognitionFromControlTarget) #[`Poincare4D.ActualBetaDesign.actualBetaRecognitionTarget,
    `Poincare4D.BetaLocalization.InteriorConditions,`Poincare4D.ActualBetaDesign.betaSphereControlTarget]
  let checkBody (n dep : Name) : CommandElabM Unit := do
    let some (.thmInfo ci) := env.find? n | throwError "Missing theorem {n}"
    unless ci.value.getUsedConstants.contains dep do throwError "Expected proof dependency {n}: {dep}"
  checkBody (N ++ `actualBetaRecognitionFromControl_holds) `Poincare4D.BetaLocalization.actualBetaRecognition_of_layers
  checkBody (N ++ `actualBetaRecognitionFromControl_holds) (N ++ `cappedLayers_holds)
  checkBody (N ++ `pieces_layer) `Poincare4D.BetaSphereBridge.sphereUniform_holds
  checkBody (N ++ `pieces_layer) `Poincare4D.BetaLocalization.cappedLayer_of_marking
  checkBody (N ++ `cappedLayers_holds) (N ++ `stereo_band_layer)
  checkBody (N ++ `cappedLayers_holds) (N ++ `quotient_homeomorph)
  -- explicit closure walk of types and values; unknown constants THROW
  let walk (roots : Array Name) : CommandElabM Nat := do
    let mut todo := roots
    let mut seen : Std.HashSet Name := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      let some ci := env.find? n | throwError "UNKNOWN CONSTANT IN CLOSURE {n}"
      seen := seen.insert n
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard closure axiom {n}"
      if ci.isUnsafe then throwError "Unsafe closure constant {n}"
      todo := todo ++ ci.type.getUsedConstants.filter (fun k => !seen.contains k)
      let deps := match ci with
        | .thmInfo v => v.value.getUsedConstants
        | .defnInfo v => v.value.getUsedConstants
        | .opaqueInfo v => v.value.getUsedConstants
        | .inductInfo v => v.all.toArray ++ v.ctors.toArray
        | .ctorInfo v => #[v.induct]
        | .recInfo v => v.rules.foldl (fun (acc : Array Name) (r : Lean.RecursorRule) => acc ++ #[r.ctor] ++ r.rhs.getUsedConstants) v.all.toArray
        | _ => #[]
      todo := todo ++ deps.filter (fun k => !seen.contains k)
    return seen.size
  let mut rejected := false
  try
    let _ ← walk #[`BetaCut_Audit_UnknownSentinel]
  catch _ => rejected := true
  unless rejected do throwError "Unknown-constant negative control failed"
  liftIO <| IO.println "UNKNOWN_CONSTANT_NEGATIVE_CONTROL_PASS"
  let total ← walk owned
  liftIO <| IO.println s!"ALL_OWNED_CLOSURE {total}"
  for r in #[N ++ `roundCover,N ++ `piece_stable,N ++ `pieces_layer,N ++ `stereo_band_layer,
      N ++ `capTransport,N ++ `quotient_homeomorph,N ++ `cappedLayers_holds,
      N ++ `actualBetaRecognitionFromControl_holds] do
    let n ← walk #[r]
    liftIO <| IO.println s!"ROOT_CLOSURE {r} {n}"
  let scope := "/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_beta_capped_layers"
  for (m,srcHash,objHash) in #[
      (`CappedLayersTarget,"86451ee8ee81fabf50d7cb166ca72ed3ca7dce983d3056ba284804599b282c20","8013f19997b481f05c981ec708425dd2a0a1981aec0db94452cde7bacb691dc9"),
      (`RoundBands,"797ceb710ee548b4bd918bd9dbd4f744ba0aa44c6a5078abde5210daef38deb9","f67a6413274e6e223a102f7537d98d4505efedfbf01cfa9a93745df4dbda7fe9"),
      (`BandPreservation,"84206d5abecb13a7b9248c864d4733c48cadbca91e20cfd48a1b760364c5e0a6","74069777082a004a76bbd2bd5ea290b8a174918d8122bd29362468d14e39828c"),
      (`BetaCutCapTransport,"4527ca73fceed43eebcbb1947631eec8aba3ae9a260dda317b8b6ae78ad6ef78","d923e3a4c6fe8181e7be773bdaae3ed8ab1fc0950a8e14d5ed89a0078c9639f5"),
      (`BetaCutCappedLayersProof,"9c6e203d26ea8fcfbb0122a088d3f05b075154946a64f13cdcf61b9f98c8dd45","03d5b0257e6ab77c551663fb16d5ea092d7b7a67e9af9e823fbf4c5e1d3046ea")] do
    let actual ← liftIO <| Lean.findOLean m
    let expected := scope ++ "/objects/" ++ m.toString ++ ".olean"
    unless actual.toString == expected do throwError "Wrong official object path {actual}"
    for (p,hash) in #[(scope ++ "/source/" ++ m.toString ++ ".lean",srcHash),(expected,objHash)] do
      let o ← liftIO <| IO.Process.output {cmd := "/usr/bin/shasum",args := #["-a","256",p]}
      unless o.exitCode == 0 && o.stdout.startsWith (hash ++ " ") do
        throwError "Source/object mismatch {p}"
  -- the earlier colliding module name must NOT resolve into this scope
  let ct ← liftIO <| Lean.findOLean `CapTransport
  if ct.toString.startsWith scope then throwError "Shadowing CapTransport object still in scope"
  let fr ← liftIO <| IO.FS.readFile (scope ++ "/TARGET_FREEZE.sha256")
  unless fr.startsWith "86451ee8ee81fabf50d7cb166ca72ed3ca7dce983d3056ba284804599b282c20 " do
    throwError "Freeze file mismatch"
  liftIO <| IO.println s!"Lean {Lean.versionString}; OWNED_TOTAL {owned.size}"
  liftIO <| IO.println "EXACT_TYPE_SAFE_STD3_EXPLICIT_CLOSURE_OFFICIAL_HASHES_PASS"

#print axioms Poincare4D.BetaCappedLayers.cappedLayers_holds
#print axioms Poincare4D.BetaCappedLayers.actualBetaRecognitionFromControl_holds
