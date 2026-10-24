import PlaneRounding
import Lean

/-! Strict all-owned gate for CL-RESUME-C3-ORIGINAL-PLANE-ROUNDING.

It audits ALL declarations of the owned modules `PlaneRoundingTarget`, `PlaneRounding` and this gate, private and
generated ones included. Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a supplied theorem without its EXACT frozen type;
- a direct supplier that the producer does not actually use.

The direct suppliers:
- root's `roundedNativeTarget_holds` (`95c27c997`), CONSUMED for rank and containment, with its ORIGINAL
  `readoutIndex`/`readoutShift`/`lChartDiffeo`;
- my `collarChart`, `collarChart_source`, `hasFDerivAt_equiv`, `originalSourceCollar_contDiff` (`ed67abec0`) and
  `creaseMap`/`smoothCrease` (`2a40bbb87`);
- Mathlib's `OpenPartialHomeomorph.contDiffAt_symm`, `restrOpen`, `mfderiv_comp`, `fderiv_comp`.

NOT claimed: a whole-original-disk immersion or the seam. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3OriginalPlaneRoundingGate
open Poincare4D.ActualC3OriginalPlaneRounding

/-- The gate's own restatement of the supplied target (so the owned audit covers this gate). -/
theorem gate_planeRounding : originalPlaneRoundingTarget := originalPlaneRoundingTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @originalPlaneRoundingExactRaw originalPlaneRoundingTarget_holds

end Poincare4D.ActualC3OriginalPlaneRoundingGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`PlaneRoundingTarget, `PlaneRounding, `AuditPlaneRounding]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditPlaneRounding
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
  let roots : Array Name := #[`Poincare4D.ActualC3OriginalPlaneRounding.originalPlaneRoundingTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ActualC3RoundingNative.roundedNativeTarget_holds,
    `Poincare4D.ActualC3NegativeNativeReadout.readoutIndex,
    `Poincare4D.ActualC3NegativeNativeReadout.readoutShift,
    `Poincare4D.ThreeStageSmoothAtlas.lChartDiffeo,
    `Poincare4D.ActualC3SourceSmoothInverse.collarChart,
    `Poincare4D.ActualC3SourceSmoothInverse.collarChart_source,
    `Poincare4D.ActualC3SourceSmoothInverse.hasFDerivAt_equiv,
    `Poincare4D.ActualC3SourceSmoothInverse.originalSourceCollar_contDiff,
    `Poincare4D.ActualC3SmoothCrease.creaseMap,
    `Poincare4D.ActualC3SmoothCrease.smoothCrease,
    `OpenPartialHomeomorph.contDiffAt_symm,
    `OpenPartialHomeomorph.restrOpen,
    `mfderiv_comp,
    `fderiv_comp]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- every supplied theorem has its EXACT frozen type
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualC3OriginalPlaneRounding.originalPlaneRoundingTarget_holds, `Poincare4D.ActualC3OriginalPlaneRounding.originalPlaneRoundingTarget),
    (`Poincare4D.ActualC3OriginalPlaneRounding.originalPlaneRounding_exact, `Poincare4D.ActualC3OriginalPlaneRounding.originalPlaneRoundingTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
