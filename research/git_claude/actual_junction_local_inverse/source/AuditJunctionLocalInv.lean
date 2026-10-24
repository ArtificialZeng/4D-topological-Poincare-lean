import JunctionLocalInvProof
import Lean

/-! Strict all-owned gate for CL-RESUME-JUNCTION-LOCAL-INVERSE.

It audits ALL declarations of the owned modules `JunctionLocalInvFreeze`, `JunctionLocalInvProof` and this gate, private
and generated ones included. Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a supplied theorem without the EXACT type of Codex-2's frozen `junctionLocalInverseTarget`;
- the target definition living in an OWNED module (it must be Codex-2's imported `JunctionLocalInverseTarget`);
- a direct supplier that the producer does not actually use;
- a missing CONSUMES edge, each checked on the consumer's own transitive closure.

Direct suppliers:
- Codex-2's committed `endpoint_readout`/`endpoint_mem`;
- my `fullLocalArcTarget_holds`, `original_attach_arc`, `arc_realization` and the arc pieces;
- the junction atlas: `jChart_parent`, `jChart_eq_parent_interior`, `localInclusion_interior_iff`, `eam_jPoint`,
  `cdisk_injective`, `cdisk_le`, `patchCoord_diskPoint`, `diskPoint_dist`, `jDiskInv_jDisk`, `jPolarC_OK`, `jPP_mem`,
  `argAt_polar`;
- `isEmbedding_blockIn`;
- the chart API: `lChartDiffeo_source`/`_apply`, `contMDiffOn_invFun`, `open_target`;
- `continuous_truncC3Map`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualJunctionLocalInverseGate
open Poincare4D.ActualJunctionLocalInverse

/-- The gate's own restatement of the supplied target (so the owned audit covers this gate). -/
theorem gate_target : Poincare4D.ActualJunctionTrackPieceCover.junctionLocalInverseTarget :=
  junctionLocalInverseTarget_holds

/-- The REAL producer through the literal raw consumer. -/
example := @junctionLocalInverseRaw junctionLocalInverseTarget_holds

end Poincare4D.ActualJunctionLocalInverseGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`JunctionLocalInvFreeze, `JunctionLocalInvProof, `AuditJunctionLocalInv]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditJunctionLocalInv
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
  let roots : Array Name := #[`Poincare4D.ActualJunctionLocalInverse.junctionLocalInverseTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ActualJunctionTrackPieceCover.endpoint_readout,
    `Poincare4D.ActualJunctionTrackPieceCover.endpoint_mem,
    `Poincare4D.ActualFullLocalArcFormula.fullLocalArcTarget_holds,
    `Poincare4D.ActualFullLocalArcFormula.original_attach_arc,
    `Poincare4D.ActualFullLocalArcFormula.arc_realization,
    `Poincare4D.ActualFullLocalArcFormula.arcLongitudinal_eq,
    `Poincare4D.ActualFullLocalArcFormula.localCoordinates_false_axis,
    `Poincare4D.ActualFullLocalArcFormula.localCoordinates_true_left,
    `Poincare4D.ActualFullLocalArcFormula.localCoordinates_true_right,
    `Poincare4D.ThreeStageSmoothAtlas.jChart_parent,
    `Poincare4D.ThreeStageSmoothAtlas.jChart_eq_parent_interior,
    `Poincare4D.ThreeStageSmoothAtlas.localInclusion_interior_iff,
    `Poincare4D.ThreeStageSmoothAtlas.eam_jPoint,
    `Poincare4D.ThreeStageSmoothAtlas.cdisk_injective,
    `Poincare4D.ThreeStageSmoothAtlas.cdisk_le,
    `Poincare4D.ThreeStageSmoothAtlas.patchCoord_diskPoint,
    `Poincare4D.ThreeStageSmoothAtlas.diskPoint_dist,
    `Poincare4D.ThreeStageSmoothAtlas.jDiskInv_jDisk,
    `Poincare4D.ThreeStageSmoothAtlas.jPolarC_OK,
    `Poincare4D.ThreeStageSmoothAtlas.jPP_mem,
    `Poincare4D.ThreeStageSmoothAtlas.argAt_polar,
    `Poincare4D.DistinguishedTorus.isEmbedding_blockIn,
    `Poincare4D.ThreeStageSmoothAtlas.lChartDiffeo_source,
    `Poincare4D.ThreeStageSmoothAtlas.lChartDiffeo_apply,
    `PartialDiffeomorph.contMDiffOn_invFun,
    `PartialDiffeomorph.open_target,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.continuous_truncC3Map]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- CONSUMES edges, each checked on the transitive closure of the consumer ALONE
  let edges : Array (Name × Name) := #[
    (`Poincare4D.ActualJunctionLocalInverse.junctionLocalInverseTarget_holds, `Poincare4D.ActualJunctionLocalInverse.track_port),
    (`Poincare4D.ActualJunctionLocalInverse.track_port, `Poincare4D.ActualFullLocalArcFormula.fullLocalArcTarget_holds),
    (`Poincare4D.ActualJunctionLocalInverse.junctionLocalInverseTarget_holds, `Poincare4D.ActualJunctionLocalInverse.seam_readout),
    (`Poincare4D.ActualJunctionLocalInverse.junctionLocalInverseTarget_holds, `Poincare4D.ActualJunctionTrackPieceCover.endpoint_readout)]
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
  -- the target must be Codex-2's IMPORTED frozen definition, not a copy in an owned module
  let tgt := `Poincare4D.ActualJunctionTrackPieceCover.junctionLocalInverseTarget
  match env.getModuleIdxFor? tgt with
  | some idx =>
    let m := moduleNames[idx.toNat]!
    if owned.contains m then throwError "The target {tgt} is defined in an owned module {m}"
    liftIO <| IO.println s!"TARGET-MODULE\t{tgt}\t{m}"
  | none => throwError "The target {tgt} is not imported"
  -- every supplied theorem has its EXACT frozen type
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualJunctionLocalInverse.junctionLocalInverseTarget_holds, `Poincare4D.ActualJunctionTrackPieceCover.junctionLocalInverseTarget),
    (`Poincare4D.ActualJunctionLocalInverse.junctionLocalInverse_exact, `Poincare4D.ActualJunctionTrackPieceCover.junctionLocalInverseTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
