import H3OriginalProtectedMixed
import Lean

open Lean Elab Command Meta
open Poincare4D.H3.OriginalImmersedLens

#check original_protected_mixed_transversality_holds
#check original_mixed_on_chosen_collar
#check original_sphere_mixed_complementary
#check two_sphere_mixed_after_interior_replacement
#print OriginalInteriorMixedRead
#print SelectedSphereAdmission

run_cmd do
  let env := (← getEnv).setExporting false
  let main := `Poincare4D.H3.OriginalImmersedLens.original_protected_mixed_transversality_holds
  let stage := `Poincare4D.H3.OriginalImmersedLens.original_mixed_on_chosen_collar
  let step := `Poincare4D.H3.OriginalImmersedLens.two_sphere_mixed_after_interior_replacement
  let transport := `Poincare4D.H3.OriginalImmersedLens.original_sphere_mixed_complementary
  let admission := `Poincare4D.H3.OriginalImmersedLens.SelectedSphereAdmission
  let read := `Poincare4D.H3.OriginalImmersedLens.OriginalInteriorMixedRead
  let noTriples := `Poincare4D.H3.OriginalImmersedLens.original_protected_no_self_triples_holds
  let noTriplesRead := `Poincare4D.H3.OriginalImmersedLens.NoSelfTriplesLensRead
  let hom := `Poincare4D.H3.OriginalImmersedLens.no_triples_homotopy_from_interior_filling
  let fixed := `Poincare4D.ActualCrossFiniteOpenControls.finiteFixedSheetsFiniteOpenControlsTarget_holds
  let fixedTarget := `Poincare4D.ActualCrossFiniteOpenControls.finiteFixedSheetsFiniteOpenControlsTarget
  let fixedStep := `Poincare4D.ActualCrossFiniteOpenControls.fixedSheetRetainingFiniteOpenControlsTarget_holds
  let stability := `Poincare4D.ActualGenericMasterStability.genericMasterStabilityTarget_holds
  let oldMixed := `Poincare4D.ActualMixedMasterStability.finite_master_mixed_stability_ball
  let mixedFinite := `Poincare4D.ActualFixedSheetTransverseStep.finite_original_mixed_coincidences
  let rangeCompl := `Poincare4D.ActualFixedSheetTransverseStep.mixed_ranges_complementary
  let selfFinite := `Poincare4D.ActualImmersionSelfPairs.finiteTransverseSelfPairsTarget_holds
  let trans := `Poincare4D.ManifoldRelativeImmersion.relativeReplacement_trans
  let some (.thmInfo prod) := env.find? fixed | throwError "Missing finite native sphere solver"
  unless prod.type == mkConst fixedTarget (prod.levelParams.map Level.param) do
    throwError "Different fixed-sheet target type"
  logInfo m!"EXACT_TARGET {fixed} {fixedTarget}"
  for n in #[main,stage] do
    let some (.thmInfo thm) := env.find? n | throwError "Missing original target {n}"
    unless #[read,admission,noTriplesRead].all (fun m => thm.type.getUsedConstants.contains m) do
      throwError "Incorrect selected-sphere data or result at {n}"
  for (n,m) in #[
      (noTriples,`H3OriginalProtectedNoSelfTriples),(noTriplesRead,`H3OriginalNoTriplesRaw),
      (hom,`H3OriginalTripleLensHomotopy),(fixed,`CrossFiniteOpenFamily),
      (fixedTarget,`CrossFiniteOpenTarget),(fixedStep,`CrossFiniteOpenStep),
      (stability,`GenericMasterStability),(oldMixed,`MixedMasterStabilityConsumer),
      (mixedFinite,`MixedDerivativeAlgebra),(rangeCompl,`MixedDerivativeAlgebra),
      (selfFinite,`ActualSelfPairsFinal),(trans,`RelativeReplacementComposition),
      (`Poincare4D.ActualSmoothMorseNormalProducts.cellBoundary3Sphere,`CanonicalCellSphere),
      (`Poincare4D.H3.OriginalNativeLens.LensSheetRead,`H3PastedContactGeometry),
      (`Poincare4D.H3.BSystem,`H3Target)] do
    let some ix := env.getModuleIdxFor? n | throwError "Missing provider {n}"
    unless env.header.moduleNames[ix.toNat]! == m do throwError "Wrong provider {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  for (n,required) in #[
      (main,#[noTriples,stage]),(stage,#[step,hom,selfFinite,`exists_open_between_and_isCompact_closure]),
      (step,#[fixed,transport,mixedFinite,trans]),(transport,#[rangeCompl]),
      (fixed,#[fixedStep]),(fixedStep,#[stability,oldMixed])] do
    let some (.thmInfo ci) := env.find? n | throwError "Missing theorem {n}"
    unless required.all (fun m => ci.value.getUsedConstants.contains m) do
      throwError "Changed direct dependencies of {n}"
    logInfo m!"DIRECT_USES_PASS {n}"

  let mut roots : Array Name := #[]
  for module in #[`H3OriginalMixedRaw, `H3OriginalMixedSphereTransport,
      `H3OriginalMixedInteriorStep, `H3OriginalProtectedMixed] do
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

#print axioms original_mixed_on_chosen_collar
#print axioms original_protected_mixed_transversality_holds

run_cmd do
  let env ← getEnv
  for m in #[`H3OriginalProtectedNoSelfTriples, `H3OriginalNoTriplesRaw, `H3OriginalTripleLensHomotopy,
      `H3PastedContactGeometry, `H3PastedSelectedSheetReads, `H3Target, `CanonicalCellSphere,
      `CrossFiniteOpenFamily, `CrossFiniteOpenTarget, `CrossFiniteOpenStep, `GenericMasterStability,
      `MixedMasterStability, `MixedMasterStabilityConsumer, `MixedDerivativeAlgebra, `ActualSelfPairsFinal, `RelativeReplacementComposition] do
    let p ← Lean.findOLean m
    liftIO <| IO.println s!"PROVIDER {m} {p}"
  liftIO <| IO.println (String.intercalate "\n" (env.header.moduleNames.map
    (fun m => s!"IMPORT_MODULE {m}")).toList)
