import TruncatedC3Incidence
import Lean

/-! Strict all-owned gate for CL-ACTUAL-TRUNCATED-C3-INCIDENCE.

It audits ALL declarations of the owned modules `TruncatedC3Target`, `TruncatedC3Incidence` and this gate, private
and generated ones included. Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a supplied theorem without its EXACT frozen type;
- a direct supplier that the producer does not actually use.

The direct suppliers:
- root's track incidence `thirdCoreTrackTarget_holds` (`724f370fc`, consumed);
- root's ledger `twoLiftOpposingLedgerTarget_holds` (`cbcec10a7`);
- the marked-chart bridge `incoming_marked_chart_unit`;
- `child_ne_parent`;
- the seam `seam_one`;
- the footprint suppliers `seam_mem_saSet` and `pushOffInterior_holds`;
- the track facts `track_props`, `depth2_mem`, `child_point_not_mem_lowSpine`;
- the interior torus `chart_not_boundary` and `innerChart_holds`.

NOT claimed: native smoothness/transversality of the opposing map, generic position, Whitney loops, framing, DET. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualTruncatedThirdCoreGate
open Poincare4D.ActualTruncatedThirdCoreIncidence

/-- The gate's own restatement of the supplied main incidence (so the owned audit covers this gate). -/
theorem gate_truncatedC3 : truncatedExtendedC3IncidenceTarget := truncatedExtendedC3IncidenceTarget_holds

/-- The gate's own restatement of the supplied real consumer. -/
theorem gate_truncatedC3Ledger : truncatedC3LedgerTarget := truncatedC3LedgerTarget_holds

/-- The REAL producers through the FROZEN literal raw consumers. -/
example := @truncatedExtendedC3IncidenceExactRaw truncatedExtendedC3IncidenceTarget_holds
example := @truncatedC3LedgerExactRaw truncatedC3LedgerTarget_holds

end Poincare4D.ActualTruncatedThirdCoreGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TruncatedC3Target, `TruncatedC3Incidence, `GateTruncatedC3]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateTruncatedC3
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
  -- the TRANSITIVE constant closure of the producers
  let roots : Array Name := #[`Poincare4D.ActualTruncatedThirdCoreIncidence.truncatedExtendedC3IncidenceTarget_holds,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.truncatedC3LedgerTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ActualThirdCoreTrack.thirdCoreTrackTarget_holds,
    `Poincare4D.ActualPhaseLiftCompression.twoLiftOpposingLedgerTarget_holds,
    `Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_unit,
    `Poincare4D.ThreeStageSmoothAtlas.child_ne_parent,
    `Poincare4D.ThreeStageMeridian.seam_one,
    `Poincare4D.ThreeStageSmoothAtlas.seam_mem_saSet,
    `Poincare4D.ActualSeamAtlasNullityDispatch.pushOffInterior_holds,
    `Poincare4D.ThreeStageMeridian.track_props,
    `Poincare4D.ThreeStageMeridian.depth2_mem,
    `Poincare4D.ThreeStageMeridian.child_point_not_mem_lowSpine,
    `Poincare4D.ThreeStageMeridian.explicitAttach_ne_outerMark,
    `Poincare4D.CoreFramedTubeBridge.explicitAttachMap_mem_boundary,
    `Poincare4D.TorusNeighborhood.chart_not_boundary,
    `Poincare4D.TorusNeighborhood.innerChart_holds,
    `Poincare4D.FiniteCorrectedOuterMark.markingTwist_center,
    `Poincare4D.FiniteKinkCore.core_outerCircle,
    `Poincare4D.FiniteKinkRetraction.homotopyFun_zero]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- every supplied theorem has its EXACT frozen type
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualTruncatedThirdCoreIncidence.truncatedExtendedC3IncidenceTarget_holds,
      `Poincare4D.ActualTruncatedThirdCoreIncidence.truncatedExtendedC3IncidenceTarget),
    (`Poincare4D.ActualTruncatedThirdCoreIncidence.truncatedC3LedgerTarget_holds,
      `Poincare4D.ActualTruncatedThirdCoreIncidence.truncatedC3LedgerTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
