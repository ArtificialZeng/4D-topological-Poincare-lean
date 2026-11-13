import BetaGeneralAdapter
import BetaScalarCover
import BetaCappingConstruction
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.BetaLocalization
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let modules : Array Name := #[`BetaLocalizationTarget,`BetaCappedLayer,`BetaLayerLocalization,`BetaGeneralAdapter,`BetaScalarCover,`BetaCappingConstruction]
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
  let proof := N ++ `betaLocalization_holds
  let target := N ++ `betaLocalizationTarget
  let some ci := env.find? proof | throwError "Missing exact proof"
  unless ci.type == mkConst target do throwError "Not exact frozen target type"
  let some idx := env.getModuleIdxFor? target | throwError "Missing target origin"
  unless env.header.moduleNames[idx.toNat]! == `BetaLocalizationTarget do
    throwError "Incorrect target origin"
  let checkType (n dep : Name) : CommandElabM Unit := do
    let some ci := env.find? n | throwError "Missing root {n}"
    unless ci.type.getUsedConstants.contains dep do throwError "Expected type dependency {n}: {dep}"
  checkType (N ++ `actualBetaRecognition_of_layers) `Poincare4D.ActualBetaDesign.actualBetaRecognitionTarget
  checkType (N ++ `beta_scalar_layers) `Poincare4D.ActualBetaDesign.betaSphereControlTarget
  let checkBody (n dep : Name) : CommandElabM Unit := do
    let some (.thmInfo ci) := env.find? n | throwError "Missing theorem {n}"
    unless ci.value.getUsedConstants.contains dep do throwError "Expected proof dependency {n}: {dep}"
  checkBody proof `Poincare4D.AnnularLayers.paste_closed
  checkBody proof (N ++ `capped_layer_majorant)
  checkBody (N ++ `capped_layer_majorant) `Poincare4D.BetaSphereBridge.sphereUniform_holds
  checkBody (N ++ `interior_layer_localization) proof
  checkBody (N ++ `interior_layer_localization) `Poincare4D.BetaSphereBridge.splice_relative
  checkBody (N ++ `actualBetaRecognition_of_layers) (N ++ `interior_layer_localization)
  -- Explicit closure walk of type AND value references: unknown constants THROW.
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
    let _ ← walk #[`BetaLocalization_Audit_UnknownSentinel]
  catch _ => rejected := true
  unless rejected do throwError "Unknown-constant negative control failed"
  liftIO <| IO.println "UNKNOWN_CONSTANT_NEGATIVE_CONTROL_PASS"
  let total ← walk owned
  liftIO <| IO.println s!"ALL_OWNED_CLOSURE {total}"
  for r in #[N ++ `preserves_layer,N ++ `capped_layer_majorant,N ++ `betaLocalization_holds,N ++ `interior_layer_localization,N ++ `actualBetaRecognition_of_layers,N ++ `scalar_layers,N ++ `beta_scalar_layers,N ++ `cappedLayer_of_marking] do
    let n ← walk #[r]
    liftIO <| IO.println s!"ROOT_CLOSURE {r} {n}"
  let scope := "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_beta_general_localization"
  for (m,srcHash,objHash) in #[
      (`BetaLocalizationTarget,"ab1d0ab5e65d41b160b541fc9685cabd4383ec2f6bf093b8670404dd673b78de","629a599877661ebffa201e550dc9414f829a1accde33daaec06e516ba333fbb0"),
      (`BetaCappedLayer,"08cc3cf1f72a36ac1dae5e119e703d27b6524457440998bb532ba12507c892db","56caebfa725311cd70b03f5c982e382a3138723111ff6f0c5cf444978efe050d"),
      (`BetaLayerLocalization,"479b8a66c04117d251ef317e9b09893a9871c95bbb08383e2e50533ca389e6ba","aa1f0b99789115f2f8ceb9725380c20f2785ab22663615edf792d28285b171af"),
      (`BetaGeneralAdapter,"1caaf25d0746856d0db07e0ace9ebb5e3e7b20f8f4bace0e60820cd57b661971","a0da94c715d33d97eb95c4fe10cb9d2795f3d2b8671059a4ad5d884c6bd3a4ea"),
      (`BetaScalarCover,"75bb98ca8fcb24b73ab95580625e21584be1a091ddcd6ff06919ff4adf811f24","f5169c3f3e7d8bdc2cd8366708d2036c745b3a6b7114b48b93fda004c2d79829"),
      (`BetaCappingConstruction,"0f808bfcf30faf56e920fa95749bb8a9837445dcc90f7ff3cce6088c74f6a883","563c98151b8203ac506622a0cc294294f400bdc8d8193924382076d929a5d276")] do
    let actual ← liftIO <| Lean.findOLean m
    let expected := scope ++ "/objects/" ++ m.toString ++ ".olean"
    unless actual.toString == expected do throwError "Wrong official object path {actual}"
    for (p,hash) in #[(scope ++ "/source/" ++ m.toString ++ ".lean",srcHash),(expected,objHash)] do
      let o ← liftIO <| IO.Process.output {cmd := "/usr/bin/shasum",args := #["-a","256",p]}
      unless o.exitCode == 0 && o.stdout.startsWith (hash ++ " ") do
        throwError "Source/object mismatch {p}"
  liftIO <| IO.println s!"Lean {Lean.versionString}; OWNED_TOTAL {owned.size}"
  liftIO <| IO.println "EXACT_TYPE_SAFE_STD3_EXPLICIT_CLOSURE_OFFICIAL_HASHES_PASS"

#print axioms Poincare4D.BetaLocalization.betaLocalization_holds

#print axioms Poincare4D.BetaLocalization.actualBetaRecognition_of_layers

#print axioms Poincare4D.BetaLocalization.beta_scalar_layers

#print axioms Poincare4D.BetaLocalization.cappedLayer_of_marking
