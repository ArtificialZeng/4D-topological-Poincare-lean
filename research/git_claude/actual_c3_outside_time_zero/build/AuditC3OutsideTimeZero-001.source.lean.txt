import C3OutsideTimeZeroImmersion
import Lean

/-! Strict all-owned gate for CL-RESUME-C3-OUTSIDE-TIME-ZERO.

It audits ALL declarations of the owned modules `C3OutsideTimeZeroTarget`, `C3OutsideTimeZeroReadout`,
`C3OutsideTimeZeroImmersion` and this gate, private and generated ones included. Axiom collection is TRANSITIVE. The
audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a supplied theorem without its EXACT frozen type;
- a direct supplier that the producers do not actually use.

The direct suppliers:
- the ORIGINAL outside seam chart: `seamChart_child`, `seamChart_parent`, `child_base_mem`, `seamDelta_pos`;
- the ORIGINAL attach formula `outsideArcFormula_holds`, the SDR `homotopyFun_outside` and the original core
  `core_on_outerPiece`;
- the actual `track_zero_seam`, the literal `truncC3Map`/`truncC3Map_inl`/`truncC3Map_inr`, `thirdCoreTrack`;
- the SAME native chart `lChartDiffeo`/`lChartDiffeo_apply` and root's `chart_derivative_injective`.

NOT claimed: a smooth original expanded-disk radial map across zero, local arcs and junctions, crossing, a whole-disk
immersion, Whitney/DET/Poincaré. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3OutsideTimeZeroGate
open Poincare4D.ActualC3OutsideTimeZero

/-- The gate's own restatements of the supplied targets (so the owned audit covers this gate). -/
theorem gate_readout : outsideSeamReadoutTarget := outsideSeamReadoutTarget_holds
theorem gate_immersion : outsideSeamImmersionTarget := outsideSeamImmersionTarget_holds

/-- The REAL producers through the FROZEN literal raw consumers. -/
example := @outsideSeamReadoutExactRaw outsideSeamReadoutTarget_holds
example := @outsideSeamImmersionExactRaw outsideSeamImmersionTarget_holds

end Poincare4D.ActualC3OutsideTimeZeroGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`C3OutsideTimeZeroTarget, `C3OutsideTimeZeroReadout, `C3OutsideTimeZeroImmersion, `AuditC3OutsideTimeZero]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditC3OutsideTimeZero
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
  let roots : Array Name := #[`Poincare4D.ActualC3OutsideTimeZero.outsideSeamReadoutTarget_holds,
    `Poincare4D.ActualC3OutsideTimeZero.outsideSeamImmersionTarget_holds,
    `Poincare4D.ActualC3OutsideTimeZero.zero_branch_track_zero_seam]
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
  let required : Array Name := #[`Poincare4D.ThreeStageSmoothAtlas.seamChart_child,
    `Poincare4D.ThreeStageSmoothAtlas.seamChart_parent,
    `Poincare4D.ThreeStageSmoothAtlas.child_base_mem,
    `Poincare4D.ThreeStageSmoothAtlas.seamDelta_pos,
    `Poincare4D.ThreeStageSmoothAtlas.outsideArcFormula_holds,
    `Poincare4D.FiniteKinkRetraction.homotopyFun_outside,
    `Poincare4D.FiniteKinkCore.core_on_outerPiece,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.track_zero_seam,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map_inl,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map_inr,
    `Poincare4D.ActualThirdCoreTrack.thirdCoreTrack,
    `Poincare4D.ThreeStageSmoothAtlas.lChartDiffeo,
    `Poincare4D.ThreeStageSmoothAtlas.lChartDiffeo_apply,
    `Poincare4D.ActualThirdCoreTrack.chart_derivative_injective]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- every supplied theorem has its EXACT frozen type
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualC3OutsideTimeZero.outsideSeamReadoutTarget_holds, `Poincare4D.ActualC3OutsideTimeZero.outsideSeamReadoutTarget),
    (`Poincare4D.ActualC3OutsideTimeZero.outsideSeamReadout_exact, `Poincare4D.ActualC3OutsideTimeZero.outsideSeamReadoutTarget),
    (`Poincare4D.ActualC3OutsideTimeZero.outsideSeamImmersionTarget_holds, `Poincare4D.ActualC3OutsideTimeZero.outsideSeamImmersionTarget),
    (`Poincare4D.ActualC3OutsideTimeZero.outsideSeamImmersion_exact, `Poincare4D.ActualC3OutsideTimeZero.outsideSeamImmersionTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
