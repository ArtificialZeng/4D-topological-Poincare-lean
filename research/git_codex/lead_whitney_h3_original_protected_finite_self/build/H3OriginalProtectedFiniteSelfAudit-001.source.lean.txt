import H3OriginalProtectedSelfBuffer
import Lean

open Lean Elab Command Meta
open Poincare4D.H3.OriginalImmersedLens
open Poincare4D.ActualImmersionSelfPairs

#check original_protected_finite_self_holds
#check original_protected_collar_open_buffer
#check lens_self_pair_has_movable_endpoint
#print OriginalProtectedFiniteSelfTarget
#print NativeSelfTransverse

run_cmd do
  let env := (← getEnv).setExporting false
  let main := `Poincare4D.H3.OriginalImmersedLens.original_protected_finite_self_holds
  let frozen := `Poincare4D.H3.OriginalImmersedLens.OriginalProtectedFiniteSelfTarget
  let immersed := `Poincare4D.H3.OriginalImmersedLens.ImmersedLensRead
  let native := `Poincare4D.ActualNativeWhitneyInteriorSelfTrans.nativeWhitneyInteriorSelfTransTarget_holds
  let nativeTarget := `Poincare4D.ActualNativeWhitneyInteriorSelfTrans.nativeWhitneyInteriorSelfTransTarget
  let finite := `Poincare4D.ActualFiniteSelfTransversality.finiteSelfTransversalityTarget_holds
  let packet := `Poincare4D.ActualFiniteSelfTransversality.exists_indexed_original_pair_data
  let cover := `Poincare4D.ActualRelativePairCover.finite_relative_pair_cover
  let data := `Poincare4D.ActualRelativePairCover.exists_pair_cover_data
  let localBuffers := `Poincare4D.ActualRelativePairCover.exists_local_relative_buffers
  let choice := `Poincare4D.ActualFiniteSelfTransversality.exists_finite_transverse_master_parameter
  let step := `Poincare4D.ActualRankTransverseStep.rankTransverseStepTarget_holds
  let residual := `Poincare4D.ActualFiniteSelfTransversality.finite_self_pairs_of_residual_and_cores
  let replacement := `Poincare4D.ActualFiniteSelfTransversality.family_relative_replacement
  let some (.thmInfo prod) := env.find? native | throwError "Missing native producer"
  unless prod.type == mkConst nativeTarget (prod.levelParams.map Level.param) do
    throwError "Different native target type"
  let some (.thmInfo terminal) := env.find? main | throwError "Missing exact target producer"
  unless terminal.type.getUsedConstants.contains frozen && terminal.type.getUsedConstants.contains immersed do
    throwError "The terminal must directly reference the frozen target and input witness"
  logInfo m!"EXACT_TARGET {main} {frozen}"
  for (n,m) in #[
      (frozen,`H3OriginalLensFiniteSelfTarget), (immersed,`H3OriginalImmersedLensRaw),
      (native,`NativeWhitneyInteriorSelfTransCore), (nativeTarget,`NativeWhitneyInteriorSelfTransTarget),
      (finite,`FiniteSelfTransversalityFinal), (packet,`OriginalPairPacket),
      (cover,`RelativePairCover), (data,`RelativePairCover), (localBuffers,`RelativePairCover),
      (choice,`FiniteTransverseChoice), (step,`RankTransverseStep),
      (residual,`ResidualTransversality), (replacement,`MasterRelativeReplacement),
      (`Poincare4D.ActualRelativePairCover.PairCoverData,`RelativePairCoverTarget),
      (`Poincare4D.H3.OriginalNativeLens.LensSheetRead,`H3PastedContactGeometry),
      (`Poincare4D.H3.OriginalNativeLens.original_h3_pasted_collar_selected_sheet_reads,`H3PastedSelectedSheetReads),
      (`Poincare4D.H3.BSystem,`H3Target)] do
    let some ix := env.getModuleIdxFor? n | throwError "Missing provider of {n}"
    unless env.header.moduleNames[ix.toNat]! == m do throwError "Wrong provider of {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  for (n,required) in #[
      (main,#[native]),(native,#[finite,`exists_open_between_and_isCompact_closure]),
      (finite,#[packet,choice,residual,replacement]),(packet,#[cover]),(cover,#[data]),
      (data,#[localBuffers]),(choice,#[step])] do
    let some (.thmInfo ci) := env.find? n | throwError "Missing theorem {n}"
    unless required.all (fun m => ci.value.getUsedConstants.contains m) do
      throwError "Changed direct dependencies of {n}"
    logInfo m!"DIRECT_USES_PASS {n}"

  let mut roots : Array Name := #[]
  for module in #[`H3OriginalProtectedFiniteSelf, `H3OriginalProtectedSelfBuffer] do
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

#print axioms original_protected_finite_self_holds
#print axioms original_protected_collar_open_buffer

run_cmd do
  let env ← getEnv
  for m in #[`H3OriginalLensFiniteSelfTarget, `H3OriginalImmersedLensRaw, `H3PastedContactGeometry,
      `H3PastedSelectedSheetReads, `H3Target, `NativeWhitneyInteriorSelfTransCore,
      `NativeWhitneyInteriorSelfTransTarget, `FiniteSelfTransversalityFinal,
      `OriginalPairPacket, `RelativePairCover, `RelativePairCoverTarget, `FiniteTransverseChoice,
      `RankTransverseStep, `ResidualTransversality, `MasterRelativeReplacement] do
    let p ← Lean.findOLean m
    liftIO <| IO.println s!"PROVIDER {m} {p}"
  liftIO <| IO.println (String.intercalate "\n" (env.header.moduleNames.map
    (fun m => s!"IMPORT_MODULE {m}")).toList)
