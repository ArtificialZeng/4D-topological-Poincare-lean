import NegativeSource
import Lean

/-! Strict all-owned gate for CL-RESUME-C3-NEGATIVE-SOURCE.

It audits ALL declarations of the owned modules `NegativeSourceTarget`, `NegativeSource` and this gate, private and
generated ones included. Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a supplied theorem without its EXACT frozen type;
- a direct supplier that the producer does not actually use.

The direct suppliers:
- root: `boxCoords`, `boxCoords_source`, `boxCoords_val`, `cornerRadial` (`fe95b2a77`); `quotient_chart_of_singleton_fibers`,
  `diskGluing_quotient`, `diskGluing_cross`, `diskGluing_inr_injective`, `originalDiskSourceTarget_holds`, `originalDiskGluing`;
- my `halfTimeHomeo` (`ec1455a02`) and the negative bound `radialLocalTime_mem_neg` (`93279dcb0`);
- `radialSource` and the literal `truncC3Map`.

NOT claimed: that the negative original image is smooth or immersed, a global smooth source atlas, seam smoothing,
ambient isotopy, Whitney/DET, the theorem. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3NegativeSourceChartGate
open Poincare4D.ActualC3NegativeSourceChart

/-- The gate's own restatement of the supplied target (so the owned audit covers this gate). -/
theorem gate_negativeSource : negativeSourceChartTarget := negativeSourceChartTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @negativeSourceChartExactRaw negativeSourceChartTarget_holds

end Poincare4D.ActualC3NegativeSourceChartGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NegativeSourceTarget, `NegativeSource, `AuditNegativeSource]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditNegativeSource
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
  let roots : Array Name := #[`Poincare4D.ActualC3NegativeSourceChart.negativeSourceChartTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ActualC3CornerSourceChart.boxCoords,
    `Poincare4D.ActualC3CornerSourceChart.boxCoords_source,
    `Poincare4D.ActualC3CornerSourceChart.boxCoords_val,
    `Poincare4D.ActualC3CornerSourceChart.cornerRadial,
    `Poincare4D.ActualOriginalC3TransverseAssembly.quotient_chart_of_singleton_fibers,
    `Poincare4D.ActualOriginalC3TransverseAssembly.diskGluing_quotient,
    `Poincare4D.ActualOriginalC3TransverseAssembly.diskGluing_cross,
    `Poincare4D.ActualOriginalC3TransverseAssembly.diskGluing_inr_injective,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskSourceTarget_holds,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskGluing,
    `Poincare4D.ActualC3LocalSourceChart.halfTimeHomeo,
    `Poincare4D.ActualC3NegativeCornerFormula.radialLocalTime_mem_neg,
    `Poincare4D.ActualThirdCoreTrack.radialSource,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- every supplied theorem has its EXACT frozen type
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualC3NegativeSourceChart.negativeSourceChartTarget_holds, `Poincare4D.ActualC3NegativeSourceChart.negativeSourceChartTarget),
    (`Poincare4D.ActualC3NegativeSourceChart.negativeSourceChart_exact, `Poincare4D.ActualC3NegativeSourceChart.negativeSourceChartTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
