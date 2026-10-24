import CrossOpenMain
import Lean

/-! All-owned std3 and safety gate for actual compact-open controlled Sard selection.
Checks all generated/private declarations, exact frozen types and genuine suppliers.
This is an author gate, not independent mathematical acceptance. -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCrossPreparationOpenControlGate
open Poincare4D.ActualCrossPreparationOpenControl


theorem gate_open_control : compactCrossDiskOpenControlTarget := compactCrossDiskOpenControlTarget_holds
example := compactCrossDiskOpenControl_raw

end Poincare4D.ActualCrossPreparationOpenControlGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CrossOpenTarget, `CrossOpenStep, `CrossOpenFinite, `CrossOpenCore, `CrossOpenMain, `AuditCrossOpen]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditCrossOpen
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
    `Poincare4D.ActualCrossPreparationOpenControl.fixedSheetRetainingOpenControlTarget_holds,
    `Poincare4D.ActualCrossPreparationOpenControl.finiteFixedSheetsOpenControlTarget_holds,
    `Poincare4D.ActualCrossPreparationOpenControl.compactCrossDiskOpenControlTarget_holds,
    `Poincare4D.ActualCrossPreparationOpenControl.compactCrossDiskOpenControl_raw]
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
  -- Compact-open control enters the real construction before actual Sard selection.
  let required : Array Name := #[
    `Poincare4D.ActualCrossPreparationOpenControl.eventually_compact_open_constraint_parameters,
    `Poincare4D.ActualCrossPreparationOpenControl.fixedSheetRetainingOpenControlTarget_holds,
    `Poincare4D.ActualCrossPreparationOpenControl.finiteFixedSheetsOpenControlTarget_holds,
    `Poincare4D.ActualFixedSheetFiniteChoice.fixedSheetFiniteChoiceTarget_holds,
    `Poincare4D.ActualGenericMasterStability.genericMasterStabilityTarget_holds,
    `Poincare4D.ActualMixedMasterStability.finite_master_mixed_stability_ball,
    `Poincare4D.ActualCompactDiskSphereCover.compactDiskSphereCoverTarget_holds,
    `Poincare4D.ActualCompactCrossDiskPreparation.finite_hits_of_sphere_cover,
    `IsCompact.eventually_forall_of_forall_eventually]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- The former conclusion-only suppliers must NOT prove this stronger result.
  let oldOutputs : Array Name := #[
    `Poincare4D.ActualCompactCrossDiskPreparation.fixedSheetRetainingTarget_holds,
    `Poincare4D.ActualCompactCrossDiskPreparation.finiteFixedSheetsPreparationTarget_holds,
    `Poincare4D.ActualCompactCrossDiskPreparation.compactCrossDiskFamilyPreparationTarget_holds]
  for r in oldOutputs do
    if seen.contains r then throwError "Unexpected reliance on old output-only supplier {r}"
    liftIO <| IO.println s!"NOT_USED\t{r}"
  -- every supplied theorem has its EXACT frozen type
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualCrossPreparationOpenControl.fixedSheetRetainingOpenControlTarget_holds,
     `Poincare4D.ActualCrossPreparationOpenControl.fixedSheetRetainingOpenControlTarget),
    (`Poincare4D.ActualCrossPreparationOpenControl.finiteFixedSheetsOpenControlTarget_holds,
     `Poincare4D.ActualCrossPreparationOpenControl.finiteFixedSheetsOpenControlTarget),
    (`Poincare4D.ActualCrossPreparationOpenControl.compactCrossDiskOpenControlTarget_holds,
     `Poincare4D.ActualCrossPreparationOpenControl.compactCrossDiskOpenControlTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t (ci.levelParams.map Level.param) do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
