import CompactMajorantBridge
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.HandleMajorantRestriction
  let F := `Poincare4D.IdealHandleModel
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`MajorantRestrictionPlan, `RestrictionTopology,
    `ComplementExtension, `RelativeRepair, `MajorantRestrictionReduction, `CompactMajorantBridge]
  let mut names : Array Name := #[]
  for m in owned do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        names := names ++ ns
        liftIO <| IO.println s!"OWNED\t{m}\t{ns.size}"
    unless found do throwError "Missing owned module {m}"
  -- Also inspect any declarations in this current audit module.
  for (n, _) in env.constants.toList do
    if (env.getModuleIdxFor? n).isNone && !names.contains n then
      names := names.push n
  for n in names do
    let some ci := env.find? n | throwError "Missing constant {n}"
    if ci.isAxiom then throwError "Owned axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy owned declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
  for (p,t) in #[(N ++ `restrictionTopology_holds,N ++ `RestrictionTopologyStatement),
      (N ++ `complementExtension_holds,N ++ `ComplementExtensionStatement),
      (N ++ `relativeRepair_holds,N ++ `RelativeRepairStatement),
      (N ++ `restrictionReduction_holds,N ++ `RestrictionReductionStatement)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "Not exactly declared statement type: {p}"
    unless names.contains p do throwError "Missing owned proof {p}"
  let target := F ++ `majorantOpenRestrictionTarget
  let residual := N ++ `OrdinaryManifoldMSP
  let conditional := F ++ `majorantOpenRestriction_of_ordinaryMSP
  let some cc := env.find? conditional | throwError "Missing conditional endpoint"
  match cc.type with
  | .forallE _ dom body _ =>
    unless dom == mkConst residual && body == mkConst target do
      throwError "Conditional endpoint has extra or changed hypotheses/conclusion"
  | _ => throwError "Conditional endpoint must explicitly take ordinary MSP"
  let some idx := env.getModuleIdxFor? target | throwError "Missing frozen target"
  unless env.header.moduleNames[idx.toNat]! == `IdealHandleTargets do
    throwError "Frozen target came from the wrong module"
  let expectedType := mkApp2 (mkConst ``Iff) (mkConst residual) (mkConst target)
  let some eqv := env.find? (N ++ `ordinaryMSP_iff_frozen) | throwError "Missing residual equivalence"
  unless eqv.type == expectedType do throwError "Residual equivalence type changed"
  -- In this partial package there must be no claimed unconditional proof.
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration"
    if ci.type == mkConst target || ci.type == mkConst residual then
      throwError "Partial package unexpectedly asserts the unproved target: {n}"
  for n in #[F ++ `majorantOpenRestriction_holds,N ++ `ordinaryManifoldMSP_holds] do
    if env.contains n then throwError "Unconditional unresolved proof unexpectedly exists: {n}"
  let root := "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_handle_model"
  let expected := root ++ "/objects/IdealHandleTargets.olean"
  let actual ← liftIO <| Lean.findOLean `IdealHandleTargets
  unless actual.toString == expected do throwError "Frozen module shadowed: {actual}"
  for (p,h) in #[(root ++ "/source/IdealHandleTargets.lean",
      "38f7b7e023d1f5a37cfc5ecac4f5763ee04e08454f3d31ad2ce65f8f15ff3c49"),
      (expected,"e15562bcaca45d5ec9c3b48622f49dc23b775af44ad22d316d7ee77001584ce6")] do
    let o ← liftIO <| IO.Process.output {cmd := "/usr/bin/shasum",args := #["-a","256",p]}
    unless o.exitCode == 0 && o.stdout.startsWith (h ++ " ") do
      throwError "Frozen source/object hash mismatch: {p}"
  -- Verify real consumption of both existing compact suppliers by the bridge.
  let some (.thmInfo br) := env.find? (N ++ `majorant_of_supported_shrinkable_core)
    | throwError "Missing compact bridge theorem"
  let used := br.value.getUsedConstants
  for n in #[`Poincare4D.IdealWholeModel.majorant_of_supported_core,
      `Poincare4D.BingShrinking.nearHomeomorphismRel_of_shrinkableRel] do
    unless used.contains n do throwError "Bridge does not consume supplier {n}"
  liftIO <| IO.println s!"OWNED_TOTAL\t{names.size}"
  liftIO <| IO.println "PARTIAL_AUDIT_EXACT_TYPES_ORIGIN_HASHES_ALL_OWNED_SAFE_STD3_PASS"
  liftIO <| IO.println "ONE_RESIDUAL_ORDINARY_MSP_OPEN_FROZEN_TARGET_NOT_PROVED"

#print axioms Poincare4D.HandleMajorantRestriction.restrictionTopology_holds
#print axioms Poincare4D.HandleMajorantRestriction.complementExtension_holds
#print axioms Poincare4D.HandleMajorantRestriction.relativeRepair_holds
#print axioms Poincare4D.IdealHandleModel.majorantOpenRestriction_of_ordinaryMSP
#print axioms Poincare4D.HandleMajorantRestriction.ordinaryMSP_iff_frozen
