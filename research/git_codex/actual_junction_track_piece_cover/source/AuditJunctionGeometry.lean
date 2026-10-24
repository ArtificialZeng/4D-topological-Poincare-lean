import JunctionEndpointCover
import JunctionTrackAssembly
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualJunctionGeometryGate
open Poincare4D.ActualJunctionTrackPieceCover
theorem gate : junctionLocalInverseTarget → junctionTrackPieceCoverTarget := junctionTrackPieceCover_of_localInverse
example := geometric_junction_cover
example := endpoint_readout
end Poincare4D.ActualJunctionGeometryGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`JunctionTrackTarget, `JunctionEndpointCoords, `JunctionEndpointReadout, `JunctionEndpointCover, `JunctionBlowupIFT, `JunctionSmoothGraph, `JunctionAngularSectors, `JunctionLocalPlane,
    `JunctionPolarReadout, `JunctionGeometricCover, `JunctionLocalInverseTarget, `JunctionTrackAssembly, `AuditJunctionGeometry]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditJunctionGeometry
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
  let roots : Array Name := #[`Poincare4D.ActualJunctionTrackPieceCover.junctionEndpointPieceCoverTarget_holds,
    `Poincare4D.ActualJunctionTrackPieceCover.endpoint_readout,
    `Poincare4D.ActualJunctionTrackPieceCover.junctionTrackPieceCover_of_localInverse,
    `Poincare4D.ActualJunctionTrackPieceCover.geometric_junction_cover]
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
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial constant in the producer closure: {n}"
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
    `Poincare4D.ThreeStageSmoothAtlas.outsideArcFormula_holds,
    `Poincare4D.FiniteKinkRetraction.homotopyFun_outside,
    `Poincare4D.ThreeStageSmoothAtlas.jChart_parent,
    `Poincare4D.ThreeStageSmoothAtlas.jDisk_jOut,
    `Poincare4D.ActualCompactChartPieceCover.ieChartCompactPieceCoverTarget_holds,
    `Poincare4D.ActualJunctionTrackPieceCover.exists_blowPhase_graph_on,
    `Poincare4D.ActualJunctionTrackPieceCover.polarReadout_reconstruct,
    `Poincare4D.ActualJunctionTrackPieceCover.local_plane_on,
    `Poincare4D.ActualJunctionOutsideCover.junctionOutsideCoverTarget_holds]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- every supplied theorem has its EXACT frozen type
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualJunctionTrackPieceCover.junctionEndpointPieceCoverTarget_holds,
     `Poincare4D.ActualJunctionTrackPieceCover.junctionEndpointPieceCoverTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  match env.find? `Poincare4D.ActualJunctionTrackPieceCover.junctionTrackPieceCover_of_localInverse with
  | some ci =>
    match ci.type with
    | .forallE _ dom cod _ =>
      unless dom == mkConst `Poincare4D.ActualJunctionTrackPieceCover.junctionLocalInverseTarget &&
          cod == mkConst `Poincare4D.ActualJunctionTrackPieceCover.junctionTrackPieceCoverTarget do
        throwError "Conditional junction assembly has a changed type"
    | _ => throwError "Conditional junction assembly is not an implication"
    liftIO <| IO.println "CONDITIONAL\tjunctionLocalInverseTarget -> junctionTrackPieceCoverTarget\tonly remaining input is explicit"
  | none => throwError "Missing conditional assembly"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
