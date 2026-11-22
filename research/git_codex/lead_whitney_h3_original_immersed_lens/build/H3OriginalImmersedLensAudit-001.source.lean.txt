import H3OriginalImmersedLensFilling
import H3OriginalLensFiniteSelfTarget
import Lean

open Lean Elab Command Meta
open Poincare4D.H3.OriginalImmersedLens

#check immerse_same_contact_collar
#check immersed_lens_from_four_patches
#check immersed_lens_homotopy_from_original_filling
#check original_rawMiddle_immersed_lens
#check original_complex_lens_read
#print ImmersedLensRead
#print OriginalRawMiddleImmersedLensTarget
#print OriginalProtectedFiniteSelfTarget

run_cmd do
  let env := (← getEnv).setExporting false
  let native := `Poincare4D.ActualNativeWhitneyCollarToImmersion.nativeWhitneyCollarToImmersionTarget_holds
  let nativeTarget := `Poincare4D.ActualNativeWhitneyCollarToImmersion.nativeWhitneyCollarToImmersionTarget
  let main := `Poincare4D.H3.OriginalImmersedLens.immerse_same_contact_collar
  let collar := `Poincare4D.H3.OriginalImmersedLens.immersed_lens_from_four_patches
  let original := `Poincare4D.H3.OriginalImmersedLens.original_rawMiddle_immersed_lens
  let contact := `Poincare4D.H3.OriginalNativeLens.original_h3_pasted_collar_selected_sheet_reads
  let paste := `Poincare4D.H3.OriginalNativeUpper.four_patch_collar_with_original_interior_filling
  let some (.thmInfo proof) := env.find? native | throwError "Missing native producer"
  unless proof.type == mkConst nativeTarget (proof.levelParams.map Level.param) do
    throwError "Different native target type"
  logInfo m!"EXACT_TARGET {native} {nativeTarget}"
  for (n,m) in #[
      (native, `NativeWhitneyCollarToImmersionCore),
      (nativeTarget, `NativeWhitneyCollarToImmersionTarget),
      (contact, `H3PastedSelectedSheetReads),
      (paste, `H3NativeCollarFillingRead),
      (`Poincare4D.H3.OriginalNativeLens.LensSheetRead, `H3PastedContactGeometry),
      (`Poincare4D.H3.OriginalNativeUpper.FourPatchCollar, `H3NativeFourPatch),
      (`Poincare4D.H3.OriginalSheetPair.BPairCertificate, `H3OriginalSheetPairRaw),
      (`Poincare4D.H3.BSystem, `H3Target),
      (`Poincare4D.H3.OriginalSheetPair.ChosenOriginalLensFilling, `H3OriginalInteriorLensFillingRaw),
      (`Poincare4D.ActualCollarImmersionBridge.planeCoordinates, `SourceCoordinates),
      (`Poincare4D.ActualImmersionSelfPairs.NativeSelfTransverse, `ActualSelfPairsTarget)] do
    let some ix := env.getModuleIdxFor? n | throwError "Missing provider of {n}"
    unless env.header.moduleNames[ix.toNat]! == m do throwError "Wrong provider of {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  for (n,required) in #[(main,#[native]),(collar,#[contact,main]),(original,#[paste,collar])] do
    let some (.thmInfo ci) := env.find? n | throwError "Missing theorem {n}"
    unless required.all (fun m => ci.value.getUsedConstants.contains m) do
      throwError "Changed direct dependencies of {n}"
    logInfo m!"DIRECT_USES_PASS {n}"

  let mut roots : Array Name := #[]
  for module in #[`H3OriginalImmersedLensRaw, `H3OriginalImmersedLens, `H3OriginalImmersedLensFilling,
      `H3OriginalLensFiniteSelfTarget] do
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

#print axioms immerse_same_contact_collar
#print axioms original_rawMiddle_immersed_lens

run_cmd do
  let env ← getEnv
  for m in #[`H3Target, `H3OriginalSheetPairRaw, `H3NativeFourPatch, `H3NativeCollarFillingRead,
      `H3OriginalInteriorLensFillingRaw, `H3PastedContactGeometry, `H3PastedSelectedSheetReads,
      `NativeWhitneyCollarToImmersionCore, `NativeWhitneyCollarToImmersionTarget,
      `SourceCoordinates, `ActualSelfPairsTarget] do
    let p ← Lean.findOLean m
    liftIO <| IO.println s!"PROVIDER {m} {p}"
  liftIO <| IO.println (String.intercalate "\n" (env.header.moduleNames.map
    (fun m => s!"IMPORT_MODULE {m}")).toList)
