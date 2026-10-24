import VariableGlobalPlaneMain
import Lean

/-! All-owned std3 and safety gate, including private/generated declarations,
and exact same-global-disk original-source plane germ. No independent semantic acceptance claimed. -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3VariableGlobalPlaneGate
open Poincare4D.ActualC3VariableGlobalPlane

theorem gate_variable_global_plane : variableGlobalPlaneTarget := variableGlobalPlaneTarget_holds
example := variableGlobalPlane_raw

end Poincare4D.ActualC3VariableGlobalPlaneGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`VariableGlobalPlaneTarget, `VariableGlobalPlaneCore, `VariableGlobalPlaneMain, `AuditVariableGlobalPlane]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditVariableGlobalPlane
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
  let roots : Array Name := #[`Poincare4D.ActualC3VariableGlobalPlane.variableGlobalPlaneTarget_holds,
    `Poincare4D.ActualC3VariableGlobalPlane.variableGlobalPlane_raw]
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
  -- Both genuine geometric suppliers must occur in the actual proof closure.
  let required : Array Name := #[
    `Poincare4D.ActualC3VariableGlobal.variableGlobalTarget_holds,
    `Poincare4D.ActualC3VariableWidthPhysical.H_one_regular,
    `Poincare4D.ActualC3OriginalPlaneRounding.planeChart,
    `Poincare4D.ActualC3OriginalPlaneRounding.planeChart_symm_contDiffAt,
    `Poincare4D.ActualC3OriginalPlaneRounding.planeChart_symm_fderiv_injective,
    `Poincare4D.ActualC3GlobalPlaneGerm.collar_norm_bounds,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskGluing,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map,
    `Poincare4D.ActualC3VariableWidth.H,
    `Poincare4D.ActualC3VariableGlobalPlane.isOpen_activeBand]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- No constant-width or convex-mixed endpoint may replace the actual new G.
  let forbidden : Array Name := #[
    `Poincare4D.ActualC3OriginalPlaneRounding.planeRounding_core,
    `Poincare4D.ActualC3OriginalPlaneRounding.originalPlaneRoundingTarget_holds,
    `Poincare4D.ActualC3GlobalRounding.globalRoundingTarget_holds,
    `Poincare4D.ActualC3GlobalPlaneGerm.globalPlaneGermTarget_holds]
  for r in forbidden do
    if seen.contains r then throwError "Unexpected old endpoint supplier {r}"
    liftIO <| IO.println s!"ABSENT\t{r}"
  -- every supplied theorem has its EXACT frozen type
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualC3VariableGlobalPlane.variableGlobalPlaneTarget_holds,
     `Poincare4D.ActualC3VariableGlobalPlane.variableGlobalPlaneTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t (ci.levelParams.map Level.param) do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
