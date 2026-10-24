import CompactChartPiece
import Lean

/-! Strict all-owned gate for CL-RESUME-COMPACT-CHART-PIECE-COVER.

It audits ALL declarations of the owned modules `CompactChartPieceTarget`, `CompactChartPiece` and this gate, private
and generated ones included. Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a supplied theorem without its EXACT frozen type;
- a direct supplier that the producer does not actually use;
- a missing CONSUMES edge: the finite producer `compact_faithful` must transitively consume the actual local producer
  `local_piece`, and the `ieSet` specialization must consume `compact_faithful`.

Direct suppliers:
- the actual chart API `PartialDiffeomorph.contMDiffOn_toFun` and `PartialDiffeomorph.open_source`;
- the SAME native chart `lChartDiffeo`/`lChartDiffeo_source`/`lChartDiffeo_apply`, with `fSrc`/`fMap`;
- Mathlib's plane `ContDiffBump` (`one_of_mem_closedBall`, `zero_of_le_dist`), `IsCompact.elim_nhds_subcover` and
  `Fintype.equivFin`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualCompactChartPieceCoverGate
open Poincare4D.ActualCompactChartPieceCover

/-- The gate's own restatement of the supplied target (so the owned audit covers this gate). -/
theorem gate_target : compactChartPieceTarget := compactChartPieceTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @compactChartPieceExactRaw compactChartPieceTarget_holds

end Poincare4D.ActualCompactChartPieceCoverGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CompactChartPieceTarget, `CompactChartPiece, `AuditCompactChartPiece]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditCompactChartPiece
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
  let roots : Array Name := #[`Poincare4D.ActualCompactChartPieceCover.compactChartPieceTarget_holds]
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
  let required : Array Name := #[`PartialDiffeomorph.contMDiffOn_toFun,
    `PartialDiffeomorph.open_source,
    `Poincare4D.ThreeStageSmoothAtlas.lChartDiffeo,
    `Poincare4D.ThreeStageSmoothAtlas.lChartDiffeo_source,
    `Poincare4D.ThreeStageSmoothAtlas.lChartDiffeo_apply,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.fSrc,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.fMap,
    `ContDiffBump.one_of_mem_closedBall,
    `ContDiffBump.zero_of_le_dist,
    `IsCompact.elim_nhds_subcover,
    `Fintype.equivFin]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- CONSUMES edges, each checked on the transitive closure of the consumer ALONE
  let edges : Array (Name × Name) := #[
    (`Poincare4D.ActualCompactChartPieceCover.compact_faithful, `Poincare4D.ActualCompactChartPieceCover.local_piece),
    (`Poincare4D.ActualCompactChartPieceCover.ieChartCompactPieceCoverTarget_holds, `Poincare4D.ActualCompactChartPieceCover.compact_faithful),
    (`Poincare4D.ActualCompactChartPieceCover.chartCompactPieceCoverTarget_holds, `Poincare4D.ActualCompactChartPieceCover.compact_faithful)]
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
    (`Poincare4D.ActualCompactChartPieceCover.compactChartPieceTarget_holds, `Poincare4D.ActualCompactChartPieceCover.compactChartPieceTarget),
    (`Poincare4D.ActualCompactChartPieceCover.compactChartPiece_exact, `Poincare4D.ActualCompactChartPieceCover.compactChartPieceTarget),
    (`Poincare4D.ActualCompactChartPieceCover.chartLocalPieceTarget_holds, `Poincare4D.ActualCompactChartPieceCover.chartLocalPieceTarget),
    (`Poincare4D.ActualCompactChartPieceCover.chartCompactPieceCoverTarget_holds, `Poincare4D.ActualCompactChartPieceCover.chartCompactPieceCoverTarget),
    (`Poincare4D.ActualCompactChartPieceCover.chartCompactPieceFaithfulTarget_holds, `Poincare4D.ActualCompactChartPieceCover.chartCompactPieceFaithfulTarget),
    (`Poincare4D.ActualCompactChartPieceCover.ieChartCompactPieceCoverTarget_holds, `Poincare4D.ActualCompactChartPieceCover.ieChartCompactPieceCoverTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
