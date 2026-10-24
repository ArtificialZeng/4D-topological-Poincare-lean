import NegativeLocalZeroMain
import Lean

/-! All-owned std3 and safety gate, including private/generated declarations,
and actual original track / old crossing chart / compact plane-image cover dependencies. No independent semantic acceptance claimed. -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNegativeLocalZeroCoverGate
open Poincare4D.ActualNegativeLocalZeroCover

theorem gate_native : negativeLocalZeroCoverTarget := negativeLocalZeroCoverTarget_holds
theorem gate_raw : negativeLocalZeroCoverTarget := negativeLocalZeroCover_raw

end Poincare4D.ActualNegativeLocalZeroCoverGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NegativeLocalZeroTarget, `NegativeLocalZeroReadout, `NegativeLocalZeroGeometry, `NegativeLocalZeroPieces, `NegativeLocalZeroUniform, `NegativeLocalZeroAway, `NegativeLocalZeroCorners, `NegativeLocalZeroCore, `NegativeLocalZeroMain, `AuditNegativeLocalZero]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditNegativeLocalZero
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
  let roots : Array Name := #[`Poincare4D.ActualNegativeLocalZeroCover.negativeLocalZeroCoverTarget_holds,
    `Poincare4D.ActualNegativeLocalZeroCover.negativeLocalZeroCover_raw]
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
  let required : Array Name := #[
    `Poincare4D.ActualNegativeLocalZeroCover.original_readout,
    `Poincare4D.ActualNegativeLocalZeroCover.arcQ_zero,
    `Poincare4D.ActualNegativeLocalZeroCover.arcQ_realization,
    `Poincare4D.ActualNegativeLocalZeroCover.away_cover,
    `Poincare4D.ActualNegativeLocalZeroCover.corner_cover,
    `Poincare4D.ActualNegativeLocalZeroCover.corner_uniform_source,
    `Poincare4D.ThreeStageSmoothAtlas.collarRadius_radialInv,
    `Poincare4D.ThreeStageSmoothAtlas.crossChart_parent,
    `Poincare4D.ActualFullLocalArcFormula.fullLocalArcTarget_holds,
    `Poincare4D.ActualNegativeCornerBlowup.blowupPlane_smooth,
    `Poincare4D.ActualNegativeCornerBlowup.blowupPlane_zero,
    `Poincare4D.ActualNegativeCornerBlowup.blowup_inverse,
    `Poincare4D.ActualNegativeCornerBlowup.exists_quadrant_parameters,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map_inr,
    `Poincare4D.ActualCompactChartPieceCover.ieChartCompactPieceCoverTarget_holds]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- every supplied theorem has its EXACT frozen type
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualNegativeLocalZeroCover.negativeLocalZeroCoverTarget_holds,
     `Poincare4D.ActualNegativeLocalZeroCover.negativeLocalZeroCoverTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
