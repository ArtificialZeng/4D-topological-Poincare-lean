import SameSphereNativeMain
import Lean

/-! Author gate for SAME sphere native transversality to original charted C3 and actual unit coefficient. All-owned/private/generated
std3 and safety, actual construction suppliers, exact target and literal raw. -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameSphereNativeTransverseGate
open Poincare4D.ActualSameSphereNativeTransverse


theorem gate_same_prepared_cap : sameSphereNativeTransverseTarget := sameSphereNativeTransverseTarget_holds
example := sameSphereNativeTransverse_raw

end Poincare4D.ActualSameSphereNativeTransverseGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SameSphereNativeTarget, `SameSphereNativeCore, `SameSphereNativeMain, `AuditSameSphereNative]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditSameSphereNative
    if owned.contains moduleName then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy: {n}"
      if ci.isAxiom then throwError "Owned axiom declaration: {n}"
      count := count + 1
      if isPrivateName n then privCount := privCount + 1
      if n.isInternalDetail then genCount := genCount + 1
      counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  -- the TRANSITIVE constant closure of the producer
  let roots : Array Name := #[
    `Poincare4D.ActualSameSphereNativeTransverse.sameSphereNativeTransverseTarget_holds,
    `Poincare4D.ActualSameSphereNativeTransverse.sameSphereNativeTransverse_raw]
  for r in roots do
    unless env.contains r do throwError "Missing producer {r}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := roots
  let mut implBy : Nat := 0
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      match env.find? n with
      | some ci =>
        if ci.isUnsafe then throwError "Unsafe constant in the producer closure: {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then implBy := implBy + 1
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value]
          | .defnInfo v => #[v.value]
          | .opaqueInfo v => #[v.value]
          | _ => #[]
        for e in vals.push ci.type do
          for m in e.getUsedConstants do
            unless seen.contains m do stack := stack.push m
      | none => throwError "Unknown constant in the producer closure: {n}"
  -- Same literal sphere, real native derivatives and actual original incidence.
  let required : Array Name := #[
    `Poincare4D.ActualSameSphereFiniteEnumeration.sameSphereFiniteEnumerationTarget_holds,
    `Poincare4D.ActualSamePreparedCapTwoLift.samePreparedCapTwoLiftTarget_holds,
    `Poincare4D.ActualCapFiniteEnumeration.capDiskEnumerationTarget_holds,
    `Poincare4D.ActualC3LocalSourceChart.c3LocalSourceChartTarget_holds,
    `Poincare4D.ActualThirdCoreTrack.thirdCoreNativeTarget_holds,
    `Poincare4D.ActualOriginalC3TransverseAssembly.original_chart_germ,
    `Poincare4D.ActualOriginalC3TransverseAssembly.native_transverse_congr_germ,
    `Poincare4D.ActualPhaseLiftCompression.unique_central_opposite_hit,
    `Poincare4D.ActualPhaseLiftCompression.native_opposing_transverse_from_central,
    `Poincare4D.ActualOriginalC3TransverseAssembly.native_transverse_unit]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualSameSphereNativeTransverse.sameSphereNativeTransverseTarget_holds,
     `Poincare4D.ActualSameSphereNativeTransverse.sameSphereNativeTransverseTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t (ci.levelParams.map Level.param) do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  -- Importing old modules must not select their unrelated existential sphere.
  let forbidden : Array Name := #[
    `Poincare4D.ActualPhaseLiftCompression.actualTwoLiftCompressionTarget_holds,
    `Poincare4D.ActualPhaseLiftCompression.twoLiftOpposingLedgerTarget_holds,
    `Poincare4D.ActualPhaseLiftCompression.compactLocalTransverseTarget_holds,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalC3TransverseAssemblyTarget_holds,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalC3NativeUnitTarget_holds]
  for n in forbidden do
    if seen.contains n then throwError "Proof reselects an existential sphere via {n}"
    liftIO <| IO.println s!"NOT_USED\t{n}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
