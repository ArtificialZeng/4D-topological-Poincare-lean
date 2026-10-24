import FixedCurveCapMain
import Lean

/-! All-owned std3 and safety gate, including private/generated declarations,
and actual fixed-target 3 < 4 Sard / generic stability / open control dependencies. No independent semantic acceptance claimed. -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFixedCurveCapAvoidanceGate
open Poincare4D.ActualFixedCurveCapAvoidance

theorem gate_native : fixedCurveCapAvoidanceTarget := fixedCurveCapAvoidanceTarget_holds
theorem gate_raw : fixedCurveCapAvoidanceTarget := fixedCurveCapAvoidance_raw

end Poincare4D.ActualFixedCurveCapAvoidanceGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`FixedCurveCapTarget, `FixedCurveSard, `FixedCurvePatch,
    `FixedCurvePackets, `FixedCurveChoice, `FixedCurveCapCore, `FixedCurveCapMain, `AuditFixedCurveCap]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditFixedCurveCap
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
  let roots : Array Name := #[`Poincare4D.ActualFixedCurveCapAvoidance.fixedCurveCapAvoidanceTarget_holds,
    `Poincare4D.ActualFixedCurveCapAvoidance.fixedCurveCapAvoidance_raw]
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
  -- efficiency clause: no import whitelist or supplier census; only the DIRECT suppliers must be used
  let required : Array Name := #[
    `Poincare4D.ActualFixedCurveCapAvoidance.exists_small_avoiding_fixed_curve_difference,
    `Poincare4D.ActualFixedCurveCapAvoidance.exists_open_fixed_curve_free_parameter_tube,
    `Poincare4D.ActualFixedCurveCapAvoidance.fixed_curve_patch_step,
    `Poincare4D.ActualFixedCurveCapAvoidance.exists_finite_fixed_curve_cover,
    `Poincare4D.ActualFixedCurveCapAvoidance.exists_finite_fixed_curve_clean_master_parameter,
    `Poincare4D.ActualProtectedCurveAvoidance.curve_pair_linear_not_surjective,
    `DifferentialGeometry.Manifold.exists_norm_lt_regular_value_on_partialDiffeomorph,
    `Poincare4D.ActualGenericMasterStability.genericMasterStabilityTarget_holds,
    `Poincare4D.ActualProtectedDiskReplacement.boundary_clean_common_ball,
    `Poincare4D.ActualCrossPreparationOpenControl.eventually_compact_open_constraint_parameters,
    `Poincare4D.ActualFiniteSelfTransversality.family_relative_replacement]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  let excluded : Array Name := #[
    `Poincare4D.ActualFiniteProtectedCurveAvoidance.finiteProtectedCurveAvoidanceTarget_holds,
    `Poincare4D.ActualProtectedCurveAvoidance.fixedCurvePatchStepTarget_holds]
  for r in excluded do
    if seen.contains r then throwError "Inapplicable old source-curve conclusion used: {r}"
    liftIO <| IO.println s!"EXCLUDES\t{r}"
  -- every supplied theorem has its EXACT frozen type
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualFixedCurveCapAvoidance.fixedCurveCapAvoidanceTarget_holds,
     `Poincare4D.ActualFixedCurveCapAvoidance.fixedCurveCapAvoidanceTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
