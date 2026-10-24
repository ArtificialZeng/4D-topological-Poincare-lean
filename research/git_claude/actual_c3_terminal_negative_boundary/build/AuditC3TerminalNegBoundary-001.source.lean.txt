import C3TerminalNegBoundary
import Lean

/-! Strict all-owned gate for CL-RESUME-C3-TERMINAL-NEGATIVE-BOUNDARY.

It audits ALL declarations of the owned modules `C3TerminalNegBoundaryTarget`, `C3TerminalNegBoundary` and this gate,
private and generated ones included. Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a supplied theorem without its EXACT frozen type;
- a direct supplier that the producer does not actually use;
- a FORBIDDEN old readout in the producer closure: root's `readout_explicit` and `negativeNativeTarget_holds`
  (only `t < 3/16`) and the old negative source chart `negativeSourceChartTarget_holds` (only `t < 1/4`).
  The gate also prints whether `chart_reads_track` is in the closure. It can only enter through the base-point witness
  in root's DEFINITION of `readoutIndex`, which uses the old rectangle's centre `(1/8, 1/8)`. That witness is part of
  the chart index, NOT a readout at `t₁`.

Direct suppliers:
- root's off-spine criterion `leftPortOffSpineTarget_holds`;
- my all-`t` `negativeCornerTarget_holds` and `norm_real_smul_circle`;
- root's `negativePhysical`, `readoutIndex`, `readoutShift`;
- the disk-chart lemma `diskChart_diskPoint`;
- the SAME native chart `lChartDiffeo`/`lChartDiffeo_apply`/`lChartDiffeo_source`;
- the literal `truncC3Map`, `originalDiskGluing` and root's `originalDiskSourceTarget_holds`;
- Mathlib's one-sided uniqueness `uniqueDiffWithinAt_Iic`/`uniqueDiffWithinAt_Ici`/`UniqueDiffWithinAt.eq_deriv` and
  `mdifferentiableAt_iff_differentiableAt`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3TerminalNegativeBoundaryGate
open Poincare4D.ActualC3TerminalNegativeBoundary

/-- The gate's own restatement of the supplied target (so the owned audit covers this gate). -/
theorem gate_target : terminalNegativeBoundaryTarget := terminalNegativeBoundaryTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @terminalNegativeBoundaryExactRaw terminalNegativeBoundaryTarget_holds

end Poincare4D.ActualC3TerminalNegativeBoundaryGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`C3TerminalNegBoundaryTarget, `C3TerminalNegBoundary, `AuditC3TerminalNegBoundary]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditC3TerminalNegBoundary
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
  let roots : Array Name := #[`Poincare4D.ActualC3TerminalNegativeBoundary.terminalNegativeBoundaryTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ActualC3RoundingNative.leftPortOffSpineTarget_holds,
    `Poincare4D.ActualC3NegativeCornerFormula.negativeCornerTarget_holds,
    `Poincare4D.ActualC3CornerFormula.norm_real_smul_circle,
    `Poincare4D.ActualC3NegativeNativeReadout.negativePhysical,
    `Poincare4D.ActualC3NegativeNativeReadout.readoutIndex,
    `Poincare4D.ActualC3NegativeNativeReadout.readoutShift,
    `Poincare4D.ThreeStageSmoothAtlas.diskChart_diskPoint,
    `Poincare4D.ThreeStageSmoothAtlas.lChartDiffeo,
    `Poincare4D.ThreeStageSmoothAtlas.lChartDiffeo_apply,
    `Poincare4D.ThreeStageSmoothAtlas.lChartDiffeo_source,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskGluing,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskSourceTarget_holds,
    `uniqueDiffWithinAt_Iic,
    `uniqueDiffWithinAt_Ici,
    `UniqueDiffWithinAt.eq_deriv,
    `mdifferentiableAt_iff_differentiableAt]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- the OLD readouts (t < 3/16) and the old negative source chart (t < 1/4) must NOT be used at t₁
  let forbidden : Array Name := #[`Poincare4D.ActualC3NegativeNativeReadout.readout_explicit,
    `Poincare4D.ActualC3NegativeNativeReadout.negativeNativeTarget_holds,
    `Poincare4D.ActualC3NegativeSourceChart.negativeSourceChartTarget_holds]
  for r in forbidden do
    if seen.contains r then throwError "FORBIDDEN old readout in the producer closure: {r}"
    liftIO <| IO.println s!"NOT-USED\t{r}\tin-environment={env.contains r}"
  -- disclosure: root's chart index carries its base-point witness (center (1/8, 1/8) of the OLD rectangle)
  let witness := `Poincare4D.ActualC3NegativeNativeReadout.chart_reads_track
  liftIO <| IO.println s!"INDEX-WITNESS\t{witness}\tin-closure={seen.contains witness}"
  -- every supplied theorem has its EXACT frozen type
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualC3TerminalNegativeBoundary.terminalNegativeBoundaryTarget_holds, `Poincare4D.ActualC3TerminalNegativeBoundary.terminalNegativeBoundaryTarget),
    (`Poincare4D.ActualC3TerminalNegativeBoundary.terminalNegativeBoundary_exact, `Poincare4D.ActualC3TerminalNegativeBoundary.terminalNegativeBoundaryTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
