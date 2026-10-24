import FullLocalArc
import Lean

/-! Strict all-owned gate for CL-RESUME-FULL-LOCAL-ARC-FORMULA.

It audits ALL declarations of the owned modules `FullLocalArcTarget`, `FullLocalArc` and this gate, private and
generated ones included. Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a supplied theorem without its EXACT frozen type;
- a direct supplier that the producer does not actually use;
- a FORBIDDEN old window producer in the closure: the `radialSource` `0 < r < 1/4` corner formulas `cornerFormulaTarget_holds`
  and `negativeCornerTarget_holds`, and `radialSource` itself. They cover only part of the arc.

Direct suppliers:
- the ORIGINAL attach and core circle: `explicitAttach_core_eq_block`, `coreCircle_apply`, `periodicFamily_interval`,
  `Path.trans_apply`;
- the ORIGINAL local boundary: `localCoordinates`, `polarMap`, the graph branches `graph_left`/`graph_middle`/`graph_right`, and
  my `localCoordinates_true_axis`;
- the ORIGINAL SDR: `homotopyFun_local`, `localHomotopy`, `homotopyAmbient`, `coefficient`;
- the literal `thirdCoreTrack`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualFullLocalArcFormulaGate
open Poincare4D.ActualFullLocalArcFormula

/-- The gate's own restatement of the supplied target (so the owned audit covers this gate). -/
theorem gate_target : fullLocalArcFormulaTarget := fullLocalArcFormulaTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @fullLocalArcFormulaExactRaw fullLocalArcFormulaTarget_holds

end Poincare4D.ActualFullLocalArcFormulaGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`FullLocalArcTarget, `FullLocalArc, `AuditFullLocalArc]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditFullLocalArc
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
  let roots : Array Name := #[`Poincare4D.ActualFullLocalArcFormula.fullLocalArcFormulaTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ThreeStageMeridian.explicitAttach_core_eq_block,
    `Poincare4D.BoundaryPeriodicFamily.coreCircle_apply,
    `Poincare4D.BoundaryPeriodicFamily.periodicFamily_interval,
    `Path.trans_apply,
    `Poincare4D.BoundaryPeriodicLocal.localCoordinates,
    `Poincare4D.BoundaryPeriodicLocal.polarMap,
    `Poincare4D.BoundaryLocalFlowbox.graph_left,
    `Poincare4D.BoundaryLocalFlowbox.graph_middle,
    `Poincare4D.BoundaryLocalFlowbox.graph_right,
    `Poincare4D.ActualC3NegativeCornerFormula.localCoordinates_true_axis,
    `Poincare4D.FiniteKinkRetraction.homotopyFun_local,
    `Poincare4D.GlobalPlumbingRetraction.localHomotopy,
    `Poincare4D.LocalPlumbingRetraction.homotopyAmbient,
    `Poincare4D.LocalPlumbingRetraction.coefficient,
    `Poincare4D.ActualThirdCoreTrack.thirdCoreTrack]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- the OLD readouts (t < 3/16) and the old negative source chart (t < 1/4) must NOT be used at t₁
  let forbidden : Array Name := #[`Poincare4D.ActualC3CornerFormula.cornerFormulaTarget_holds,
    `Poincare4D.ActualC3NegativeCornerFormula.negativeCornerTarget_holds,
    `Poincare4D.ActualThirdCoreTrack.radialSource]
  for r in forbidden do
    if seen.contains r then throwError "FORBIDDEN old readout in the producer closure: {r}"
    liftIO <| IO.println s!"NOT-USED\t{r}\tin-environment={env.contains r}"
  -- every supplied theorem has its EXACT frozen type
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualFullLocalArcFormula.fullLocalArcFormulaTarget_holds, `Poincare4D.ActualFullLocalArcFormula.fullLocalArcFormulaTarget),
    (`Poincare4D.ActualFullLocalArcFormula.fullLocalArcFormula_exact, `Poincare4D.ActualFullLocalArcFormula.fullLocalArcFormulaTarget),
    (`Poincare4D.ActualFullLocalArcFormula.fullLocalArcTarget_holds, `Poincare4D.ActualFullLocalArcFormula.fullLocalArcTarget),
    (`Poincare4D.ActualFullLocalArcFormula.localArcPiecesTarget_holds, `Poincare4D.ActualFullLocalArcFormula.localArcPiecesTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
