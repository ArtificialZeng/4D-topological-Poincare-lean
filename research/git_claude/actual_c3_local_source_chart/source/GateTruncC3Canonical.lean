import TruncC3CanonicalIncidence
import Lean

/-! Strict all-owned gate for the same-map interface extraction (integration `e38a03ae7`).

It audits ALL declarations of the owned modules `TruncC3CanonicalTarget`, `TruncC3CanonicalIncidence` and this gate,
private and generated ones included. Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a supplied theorem without its EXACT frozen type;
- a target producer that is not literally `truncC3Map_single_torus_incidence`;
- a direct supplier that the producer does not actually use.

The direct suppliers:
- root's track incidence `thirdCoreTrackTarget_holds` and `thirdCoreTrack_at_crossing` (`724f370fc`);
- `incoming_marked_chart_unit`, `innerChart_holds`, `chart_not_boundary` and `child_ne_parent`;
- the literal `truncC3Map`, `truncC3Map_inr`, `betaPt` and `neg_betaPt` (`5f3988c1a`, old module unchanged).

NOT claimed: native smoothness/transversality, the compact/local native sphere assembly (root), DET. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualTruncC3CanonicalGate
open Poincare4D.ActualTruncatedThirdCoreIncidence

/-- The gate's own restatement of the supplied same-map target (so the owned audit covers this gate). -/
theorem gate_truncC3Canonical : truncC3MapSingleTorusIncidenceTarget := truncC3MapSingleTorusIncidenceTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @truncC3MapSingleTorusIncidenceExactRaw truncC3MapSingleTorusIncidenceTarget_holds

end Poincare4D.ActualTruncC3CanonicalGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TruncC3CanonicalTarget, `TruncC3CanonicalIncidence, `GateTruncC3Canonical]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateTruncC3Canonical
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
  let roots : Array Name := #[`Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3MapSingleTorusIncidenceTarget_holds,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.truncatedExtendedC3IncidenceTarget_of_canonical]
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
  let required : Array Name := #[`Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map_single_torus_incidence,
    `Poincare4D.ActualThirdCoreTrack.thirdCoreTrackTarget_holds,
    `Poincare4D.ActualThirdCoreTrack.thirdCoreTrack_at_crossing,
    `Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_unit,
    `Poincare4D.TorusNeighborhood.innerChart_holds,
    `Poincare4D.TorusNeighborhood.chart_not_boundary,
    `Poincare4D.ThreeStageSmoothAtlas.child_ne_parent,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map_inr,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.betaPt,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.neg_betaPt]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- every supplied theorem has its EXACT frozen type
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3MapSingleTorusIncidenceTarget_holds,
      `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3MapSingleTorusIncidenceTarget),
    (`Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3MapSingleTorusIncidence_exact,
      `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3MapSingleTorusIncidenceTarget),
    (`Poincare4D.ActualTruncatedThirdCoreIncidence.truncatedExtendedC3IncidenceTarget_of_canonical,
      `Poincare4D.ActualTruncatedThirdCoreIncidence.truncatedExtendedC3IncidenceTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  -- the target producer is LITERALLY the same-map lemma (no other witness)
  match env.find? `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3MapSingleTorusIncidenceTarget_holds with
  | some (.thmInfo v) =>
    unless v.value.isConstOf `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map_single_torus_incidence do
      throwError "The target producer is not literally truncC3Map_single_torus_incidence"
    liftIO <| IO.println s!"LITERAL\ttruncC3MapSingleTorusIncidenceTarget_holds := truncC3Map_single_torus_incidence"
  | _ => throwError "Producer is not a theorem"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
