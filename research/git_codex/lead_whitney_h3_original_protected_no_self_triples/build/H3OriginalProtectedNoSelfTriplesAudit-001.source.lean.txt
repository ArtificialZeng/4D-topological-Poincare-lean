import H3OriginalProtectedNoSelfTriples
import Lean

open Lean Elab Command Meta
open Poincare4D.H3.OriginalImmersedLens

#check original_protected_no_self_triples_holds
#check original_no_self_triples_on_chosen_collar
#check finite_triple_exclusion_after_interior_replacement
#check no_triples_homotopy_from_interior_filling
#print NoSelfTriplesLensRead
#print InteriorReplacement

run_cmd do
  let env := (← getEnv).setExporting false
  let main := `Poincare4D.H3.OriginalImmersedLens.original_protected_no_self_triples_holds
  let stage := `Poincare4D.H3.OriginalImmersedLens.original_no_self_triples_on_chosen_collar
  let read := `Poincare4D.H3.OriginalImmersedLens.NoSelfTriplesLensRead
  let immersed := `Poincare4D.H3.OriginalImmersedLens.ImmersedLensRead
  let finiteSelf := `Poincare4D.H3.OriginalImmersedLens.original_protected_finite_self_holds
  let buffer := `Poincare4D.H3.OriginalImmersedLens.original_protected_collar_open_buffer
  let step := `Poincare4D.H3.OriginalImmersedLens.finite_triple_exclusion_after_interior_replacement
  let lensHom := `Poincare4D.H3.OriginalImmersedLens.no_triples_homotopy_from_interior_filling
  let triple := `Poincare4D.ActualFiniteTripleExclusion.finiteTripleExclusionTarget_holds
  let frozen := `Poincare4D.ActualFiniteTripleExclusion.finiteTripleExclusionTarget
  let incl := `Poincare4D.ActualNativeWhitneyInteriorSelfTrans.native_selfTransverse_open_inclusion_iff
  let trans := `Poincare4D.ManifoldRelativeImmersion.relativeReplacement_trans
  let packets := `Poincare4D.ActualFiniteTripleExclusion.exists_indexed_original_triple_data
  let data := `Poincare4D.ActualFiniteTripleExclusion.exists_original_triple_data
  let movable := `Poincare4D.ActualFiniteTripleExclusion.exists_two_movable_order
  let bumps := `Poincare4D.ActualLocalTripleExclusion.exists_two_actual_triple_bumps
  let ball := `Poincare4D.ActualTripleMasterBall.tripleMasterBallTarget_holds
  let choice := `Poincare4D.ActualFiniteTripleExclusion.exists_finite_triple_free_master_parameter
  let patch := `Poincare4D.ActualTriplePatchStep.fixedTriplePatchStepTarget_holds
  let exclude := `Poincare4D.ActualFiniteTripleExclusion.no_selfTriples_of_uniform_separation_and_processed
  let relative := `Poincare4D.ActualFiniteTripleExclusion.triple_master_relative_replacement
  let some (.thmInfo prod) := env.find? triple | throwError "Missing triple producer"
  unless prod.type == mkConst frozen (prod.levelParams.map Level.param) do
    throwError "Different native triple target type"
  logInfo m!"EXACT_TARGET {triple} {frozen}"
  for n in #[main, stage] do
    let some (.thmInfo theoremInfo) := env.find? n | throwError "Missing original target {n}"
    unless theoremInfo.type.getUsedConstants.contains read &&
        theoremInfo.type.getUsedConstants.contains immersed do
      throwError "Different original input or result type {n}"
  for (n,m) in #[
      (finiteSelf,`H3OriginalProtectedFiniteSelf),(buffer,`H3OriginalProtectedSelfBuffer),
      (immersed,`H3OriginalImmersedLensRaw),(triple,`FiniteTripleExclusionFinal),
      (frozen,`FiniteTripleExclusionTarget),(incl,`NativeWhitneyInteriorSelfTransCore),
      (trans,`RelativeReplacementComposition),(packets,`OriginalTriplePacket),
      (data,`OriginalTriplePacket),(movable,`OriginalTripleGeometry),(bumps,`ActualTripleBumps),
      (ball,`TripleMasterBall),(choice,`FiniteTripleChoice),(patch,`FixedTriplePatchStep),
      (exclude,`FiniteTripleNoCoincidences),(relative,`TripleMasterRelative),
      (`Poincare4D.H3.OriginalNativeLens.LensSheetRead,`H3PastedContactGeometry),
      (`Poincare4D.ActualCollarImmersionBridge.planeCoordinates,`SourceCoordinates),
      (`Poincare4D.H3.BSystem,`H3Target)] do
    let some ix := env.getModuleIdxFor? n | throwError "Missing provider of {n}"
    unless env.header.moduleNames[ix.toNat]! == m do throwError "Wrong provider of {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  for (n,required) in #[
      (main,#[finiteSelf,stage]),(stage,#[step,buffer,lensHom]),(step,#[triple,incl,trans]),
      (triple,#[packets,ball,choice,exclude,relative]),(packets,#[data]),(data,#[movable,bumps]),
      (choice,#[patch])] do
    let some (.thmInfo ci) := env.find? n | throwError "Missing theorem {n}"
    unless required.all (fun m => ci.value.getUsedConstants.contains m) do
      throwError "Changed direct dependencies of {n}"
    logInfo m!"DIRECT_USES_PASS {n}"

  let mut roots : Array Name := #[]
  for module in #[`H3OriginalNoTriplesRaw, `H3OriginalInteriorTripleStep,
      `H3OriginalTripleLensHomotopy, `H3OriginalProtectedNoSelfTriples] do
    let some ix := env.getModuleIdx? module | throwError "Missing module {module}"
    let some mod := env.header.moduleData[ix.toNat]? | throwError "Missing module data {module}"
    unless !mod.constNames.isEmpty do throwError "No owned declarations in {module}"
    for n in mod.constNames do
      let some ci := env.find? n | throwError "Missing owned declaration {n}"
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some ix.toNat do
        throwError "Wrong owned origin for {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
      roots := roots.push n
    logInfo m!"OWNED_MODULE {module} declarations={mod.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let runtime := #[
    (`Lean.Name.anonymous,`Lean.Name.anonymous._override),
    (`Lean.Name.str,`Lean.Name.str._override),
    (`Lean.Name.num,`Lean.Name.num._override),
    (`Nat.repr,`Nat.reprFast),
    (`List.attachWith, Name.str (Name.str (Name.num `_private.Init.Data.List.Attach 0) "List") "attachWithImpl"),
    (`Array.foldlM,`Array.foldlMUnsafe)]
  let mut overrides : Array (Name × Name) := #[]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut pending := roots
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let some ix := env.getModuleIdxFor? n | throwError "Unowned implementation {n}"
        unless (runtime.contains (n,impl)) && env.header.moduleNames[ix.toNat]!.toString.startsWith "Init." do
          throwError "Unexpected implementation override {n} → {impl}"
        overrides := overrides.push (n,impl)
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo info => #[info.value]
        | .defnInfo info => #[info.value]
        | .opaqueInfo info => #[info.value]
        | .recInfo info => info.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo info => info.all ++ info.ctors
        | .ctorInfo info => [info.induct]
        | .recInfo info => info.all ++ info.rules.map RecursorRule.ctor
        | _ => []
      for name in structural do
        unless seen.contains name do pending := pending.push name
      for expr in values.push ci.type do
        for name in expr.getUsedConstants do
          unless seen.contains name do pending := pending.push name
  for (n, impl) in overrides do
    if seen.contains impl then throwError "Runtime override {impl} cited in the kernel closure of {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  logInfo m!"INIT_RUNTIME_OVERRIDE_PASS {overrides}"
  logInfo m!"AUDIT PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms original_protected_no_self_triples_holds
#print axioms original_no_self_triples_on_chosen_collar

run_cmd do
  let env ← getEnv
  for m in #[`H3OriginalProtectedFiniteSelf, `H3OriginalProtectedSelfBuffer,
      `H3OriginalImmersedLensRaw, `H3PastedContactGeometry, `SourceCoordinates, `H3Target,
      `FiniteTripleExclusionFinal, `FiniteTripleExclusionTarget, `NativeWhitneyInteriorSelfTransCore,
      `RelativeReplacementComposition, `OriginalTriplePacket, `OriginalTripleGeometry,
      `ActualTripleBumps, `TripleMasterBall, `FiniteTripleChoice, `FixedTriplePatchStep,
      `FiniteTripleNoCoincidences, `TripleMasterRelative] do
    let p ← Lean.findOLean m
    liftIO <| IO.println s!"PROVIDER {m} {p}"
  liftIO <| IO.println (String.intercalate "\n" (env.header.moduleNames.map
    (fun m => s!"IMPORT_MODULE {m}")).toList)
