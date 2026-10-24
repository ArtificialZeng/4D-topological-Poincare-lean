import ImmersedOpposingCapMain
import Lean

/-! All owned/private/generated std3 audit, transitive safety, exact raw target,
and actual supplier uses. This does not certify original C3 geometry. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualImmersedOpposingCapPreparationGate
open ActualImmersedOpposingCapPreparation

theorem gate : immersedOpposingCapPreparationTarget := immersedOpposingCapPreparationTarget_holds
example := immersedOpposingCapPreparation_raw
end Poincare4D.ActualImmersedOpposingCapPreparationGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ImmersedOpposingCapTarget, `ImmersedOpposingCapAngles, `ImmersedOpposingCapAvoidance, `ImmersedOpposingCapCore, `ImmersedOpposingCapMain, `AuditImmersedOpposingCap]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `AuditImmersedOpposingCap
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
  let roots : Array Name := #[
    `Poincare4D.ActualImmersedOpposingCapPreparation.immersedOpposingCapPreparationTarget_holds,
    `Poincare4D.ActualImmersedOpposingCapPreparation.immersedOpposingCapPreparation_raw,
    `Poincare4D.ActualImmersedOpposingCapPreparation.betaPt_eq_neg_crossing]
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
  -- Fresh cap, actual compact collar separation, and true generic preparation.
  let required : Array Name := #[
    `Poincare4D.ActualImmersedOpposingCapPreparation.immersedGenericCapAvoidanceTarget_holds,
    `Poincare4D.ActualIncomingGenericCap.actualIncomingGenericCapTarget_holds,
    `Poincare4D.ActualPhaseLiftCompression.exists_transition_annulus_avoiding_opposing,
    `Poincare4D.ActualCollaredFiniteHits.collaredFiniteHitsTarget_holds,
    `Poincare4D.ActualImmersionSelfPairs.finiteTransverseSelfPairsTarget_holds]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- The old cap/ledger for truncC3Map was NOT transferred to g.
  for n in #[
    `Poincare4D.ActualIncomingGenericCap.originalC3GenericCapAvoidanceTarget_holds,
    `Poincare4D.ActualOriginalCollaredFiniteCap.originalCollaredFiniteCapTarget_holds] do
    if seen.contains n then throwError "Old opposing-map proof was incorrectly reused: {n}"
    liftIO <| IO.println s!"NOT_USED_OLD_OPPOSING\t{n}"
  let supplied : Array (Name × Name) := #[
    (`Poincare4D.ActualImmersedOpposingCapPreparation.immersedOpposingCapPreparationTarget_holds,
     `Poincare4D.ActualImmersedOpposingCapPreparation.immersedOpposingCapPreparationTarget)]
  for (p, t) in supplied do
    match env.find? p with
    | some ci =>
      unless ci.type == mkConst t (ci.levelParams.map Level.param) do throwError "{p} does not have the exact frozen type {t}"
      liftIO <| IO.println s!"SUPPLIED\t{t}\t(exact frozen type, by {p})"
    | none => throwError "Missing {p}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
