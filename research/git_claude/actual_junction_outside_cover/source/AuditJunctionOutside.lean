import JunctionOutside
import Lean

/-! Strict all-owned gate for CL-RESUME-JUNCTION-OUTSIDE-COVER.

It audits ALL declarations of the owned modules `JunctionOutsideTarget`, `JunctionOutside` and this gate, private and
generated ones included. Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a supplied theorem without its EXACT frozen type;
- a direct supplier that the producer does not actually use;
- a missing CONSUMES edge, each checked on the consumer's own transitive closure: the target producer consumes the
  junction chart readout, which consumes the physical exactness, and the cover consumes my compact-chart producer;
- a FORBIDDEN dependency: Codex-2's endpoint theorem (its LOCAL-half scope is NOT used).

Direct suppliers (the committed atlas and originals):
- `outsideArcFormula_holds`, `homotopyFun_outside`, `outsideHomotopy`, `thirdCoreTrack`, `truncC3Map_inr`;
- the junction chart: `jChart_parent`, `jWC_out`, `jDisk_jOut`, `cdisk_out`, `jDist_PP`, `jEta_pos`;
- the radius bounds: `parent_base_free` and `jz_slice_norm`;
- the circle equality `AddCircle.coe_add_period`;
- my `ieChartCompactPieceCoverTarget_holds`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualJunctionOutsideCoverGate
open Poincare4D.ActualJunctionOutsideCover

/-- The gate's own restatement of the supplied target (so the owned audit covers this gate). -/
theorem gate_target : junctionOutsideCoverTarget := junctionOutsideCoverTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @junctionOutsideCoverExactRaw junctionOutsideCoverTarget_holds

end Poincare4D.ActualJunctionOutsideCoverGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`JunctionOutsideTarget, `JunctionOutside, `AuditJunctionOutside]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditJunctionOutside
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
  let roots : Array Name := #[`Poincare4D.ActualJunctionOutsideCover.junctionOutsideCoverTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ThreeStageSmoothAtlas.outsideArcFormula_holds,
    `Poincare4D.FiniteKinkRetraction.homotopyFun_outside,
    `Poincare4D.FiniteKinkRetraction.outsideHomotopy,
    `Poincare4D.ActualThirdCoreTrack.thirdCoreTrack,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map_inr,
    `Poincare4D.ThreeStageSmoothAtlas.jChart_parent,
    `Poincare4D.ThreeStageSmoothAtlas.jWC_out,
    `Poincare4D.ThreeStageSmoothAtlas.jDisk_jOut,
    `Poincare4D.ThreeStageSmoothAtlas.cdisk_out,
    `Poincare4D.ThreeStageSmoothAtlas.jDist_PP,
    `Poincare4D.ThreeStageSmoothAtlas.jEta_pos,
    `Poincare4D.ThreeStageSmoothAtlas.parent_base_free,
    `Poincare4D.ThreeStageSmoothAtlas.jz_slice_norm,
    `AddCircle.coe_add_period,
    `Poincare4D.ActualCompactChartPieceCover.ieChartCompactPieceCoverTarget_holds]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- CONSUMES edges, each checked on the transitive closure of the consumer ALONE
  let edges : Array (Name × Name) := #[
    (`Poincare4D.ActualJunctionOutsideCover.junctionOutsideCoverTarget_holds, `Poincare4D.ActualJunctionOutsideCover.chart_readout),
    (`Poincare4D.ActualJunctionOutsideCover.chart_readout, `Poincare4D.ActualJunctionOutsideCover.physical),
    (`Poincare4D.ActualJunctionOutsideCover.junctionOutsideCoverTarget_holds, `Poincare4D.ActualCompactChartPieceCover.ieChartCompactPieceCoverTarget_holds)]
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
  -- Codex-2's LOCAL-half / endpoint-only work is NOT a dependency
  let forbidden : Array Name := #[`Poincare4D.ActualJunctionTrackPieceCover.endpoint_readout,
    `Poincare4D.ActualJunctionTrackPieceCover.junctionTrackPieceCoverTarget]
  for r in forbidden do
    if seen.contains r then throwError "FORBIDDEN dependency in the producer closure: {r}"
    liftIO <| IO.println s!"NOT-USED\t{r}\tin-environment={env.contains r}"
  -- every supplied theorem has its EXACT frozen type
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualJunctionOutsideCover.junctionOutsideCoverTarget_holds, `Poincare4D.ActualJunctionOutsideCover.junctionOutsideCoverTarget),
    (`Poincare4D.ActualJunctionOutsideCover.junctionOutsideCover_exact, `Poincare4D.ActualJunctionOutsideCover.junctionOutsideCoverTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
