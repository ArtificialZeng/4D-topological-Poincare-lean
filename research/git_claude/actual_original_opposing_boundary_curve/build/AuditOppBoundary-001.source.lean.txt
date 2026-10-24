import OppBoundary
import Lean

/-! Strict all-owned gate for CL-RESUME-ORIGINAL-OPPOSING-BOUNDARY-CURVE.

It audits ALL declarations of the owned modules `OppBoundaryTarget`, `OppBoundary` and this gate, private and generated
ones included. Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a supplied theorem without its EXACT frozen type;
- a direct supplier that the producer does not actually use;
- a missing CONSUMES edge, checked on the consumer's own transitive closure.

Direct suppliers:
- the ORIGINAL `originalDiskGluing`, `originalHit`, `crossingSource`, `outerRadius_pos`, and the marked chart
  `ieMarkedChart`;
- Mathlib's polar form `Complex.norm_mul_exp_arg_mul_I`, `Complex.exp_two_pi_mul_I`, `Complex.neg_pi_lt_arg`,
  `Complex.arg_le_pi`, `Complex.norm_exp_ofReal_mul_I`, and `Complex.contDiff_exp`, `ContMDiff.comp`,
  `ContDiff.contMDiff`, `isCompact_sphere`, `IsCompact.image`, `IsCompact.isClosed`, `Set.image_comp`,
  `sphere_subset_closedBall`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalOpposingBoundaryCurveGate
open Poincare4D.ActualOriginalOpposingBoundaryCurve

/-- The gate's own restatement of the supplied target (so the owned audit covers this gate). -/
theorem gate_target : opposingBoundaryCurveTarget := opposingBoundaryCurveTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @opposingBoundaryCurveExactRaw opposingBoundaryCurveTarget_holds

end Poincare4D.ActualOriginalOpposingBoundaryCurveGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OppBoundaryTarget, `OppBoundary, `AuditOppBoundary]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditOppBoundary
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
  let roots : Array Name := #[`Poincare4D.ActualOriginalOpposingBoundaryCurve.opposingBoundaryCurveTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskGluing,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalHit,
    `Poincare4D.ActualThirdCoreTrack.crossingSource,
    `Poincare4D.FiniteKinkPorts.outerRadius_pos,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.ieMarkedChart,
    `Complex.norm_mul_exp_arg_mul_I,
    `Complex.exp_two_pi_mul_I,
    `Complex.neg_pi_lt_arg,
    `Complex.arg_le_pi,
    `Complex.norm_exp_ofReal_mul_I,
    `Complex.contDiff_exp,
    `ContMDiff.comp,
    `ContDiff.contMDiff,
    `isCompact_sphere,
    `IsCompact.image,
    `IsCompact.isClosed,
    `Set.image_comp,
    `Metric.sphere_subset_closedBall]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- CONSUMES edges, each checked on the transitive closure of the consumer ALONE
  let edges : Array (Name × Name) := #[
    (`Poincare4D.ActualOriginalOpposingBoundaryCurve.opposingBoundaryCurveTarget_holds, `Poincare4D.ActualOriginalOpposingBoundaryCurve.circle_image),
    (`Poincare4D.ActualOriginalOpposingBoundaryCurve.opposingBoundaryCurveTarget_holds, `Poincare4D.ActualOriginalOpposingBoundaryCurve.hit_norm)]
  for (consumer, producer) in edges do
    let mut seenF : Std.HashSet Name := {}
    let mut stackF : Array Name := #[consumer]
    while !stackF.isEmpty do
      let n := stackF.back!
      stackF := stackF.pop
      unless seenF.contains n do
        seenF := seenF.insert n
        match env.find? n with
        | some ci =>
          let vals : Array Expr := match ci with
            | .thmInfo v => #[v.value]
            | .defnInfo v => #[v.value]
            | .opaqueInfo v => #[v.value]
            | _ => #[]
          for e in vals.push ci.type do
            for m in e.getUsedConstants do
              unless seenF.contains m do stackF := stackF.push m
        | none => throwError "Unknown constant in the closure of {consumer}: {n}"
    unless seenF.contains producer do throwError "{consumer} does not consume {producer}"
    liftIO <| IO.println s!"CONSUMES\t{consumer}\t{producer}"
  -- every supplied theorem has its EXACT frozen type
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualOriginalOpposingBoundaryCurve.opposingBoundaryCurveTarget_holds, `Poincare4D.ActualOriginalOpposingBoundaryCurve.opposingBoundaryCurveTarget),
    (`Poincare4D.ActualOriginalOpposingBoundaryCurve.opposingBoundaryCurve_exact, `Poincare4D.ActualOriginalOpposingBoundaryCurve.opposingBoundaryCurveTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
