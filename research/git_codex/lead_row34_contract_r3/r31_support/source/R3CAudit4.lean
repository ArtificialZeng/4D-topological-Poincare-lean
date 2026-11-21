import R3CB7R31Witness
import R3CB7ReviewProbe
import R3CB7ActualPi1
import R3CB8ActualCut
import R3CB8ActualSuccessor
import R3CB8RadialContact
import R3CB8ContactInStage
import R3CB8RightFaceJets
import R3CB9LastTower

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open Thm51Rows34 PlacementContractR3
open Thm51Rows34.R2 (AnnulusCircle)

example : Nonempty (SubTower (m := 2) (G := unaryHost) unaryPort) := unarySubTower

example : ∃ z : AnnulusCircle unary unaryTerminalPort, ∃ p : S1 × S1,
    blockIn unary 3 3 le_rfl unaryTerminalPort.1 (generatorCircle unary 3 unaryTerminalPort z) =
      distinguishedTorus unary 3 3 le_rfl unaryTerminalPort.1 unaryTerminalPort.2 p :=
  unary_terminal_top_contact

private def halfTime : unitInterval := ⟨1/2,by constructor <;> norm_num⟩

example (z : AnnulusCircle unary unaryTerminalPort) :
    shadowRay unary unaryTerminalPort (z,halfTime) ≠ shadowRay unary unaryTerminalPort (z,1) := by
  intro h
  have hp : (0 : ℝ) < halfTime.val := by norm_num [halfTime]
  have he := shadowRay_injective_positive (Q := unary) (a := unaryTerminalPort)
    (p := (z,halfTime)) (q := (z,1)) hp h
  have ht : (halfTime : ℝ) = 1 :=
    congrArg (fun x : AnnulusCircle unary unaryTerminalPort × unitInterval => x.2.val) he
  norm_num [halfTime] at ht

example (z : AnnulusCircle unary unaryTerminalPort) (t : unitInterval) :
    annulusExtension (shadowRay unary unaryTerminalPort) (z,(t : ℝ)) =
      (shadowRay unary unaryTerminalPort (z,t)).val :=
  annulusExtension_eq (shadowRay unary unaryTerminalPort) z t

end Poincare4D.Row34R31

private def ownedModules : Array Lean.Name := #[
  `R3CStatementsR31, `R3CAssemblyR31, `R3CB7R31Witness, `R3CB7ReviewProbe, `R3CB7ActualPi1,
  `R3CB8TopCoordinates, `R3CB8AttachmentTop, `R3CB8TopStage, `R3CB8ShadowRays,
  `R3CB8RaySeparation, `R3CB8LastHit, `R3CB8InnerFrontier, `R3CB8ShadowConsumer,
  `R3CB8ShadowCut, `R3CB8ActualCut, `R3CB8AnnulusExtension, `R3CB8CorrectionReduction,
  `R3CB8RadialContact, `R3CB8ContactInStage, `R3CB8RightFaceJets, `R3CB8MatchedBoundary, `R3CB8ChainAppend, `R3CB8ActualSuccessor, `R3CB9LastTower]

open Lean Elab Command in
run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let root := "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_row34_contract_r3"
  for manifest in #["STATEMENT_FREEZE_R3.sha256", "STATEMENT_FREEZE_B4_B5.sha256",
      "R3CAudit3-sources.sha256", "STATEMENT_FREEZE_R31.sha256", "R3CAudit4-sources.sha256"] do
    let check ← IO.Process.output {
      cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", manifest], cwd := some root
    }
    unless check.exitCode == 0 do
      throwError "Source fingerprint mismatch {manifest}: {check.stdout} {check.stderr}"
  let env := (← getEnv).setExporting false
  let mut roots : Array Name := #[]
  for moduleName in ownedModules do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {moduleName}"
    if data.constNames.isEmpty then
      throwError "Empty module {moduleName}"
    for name in data.constNames do
      unless env.getModuleIdxFor? name == some idx do
        throwError "Unexpected declaration owner {moduleName} {name}"
      let some info := env.find? name | throwError "Missing declaration {name}"
      if info.isAxiom || info.isUnsafe || info.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unaccepted declaration {name}"
      roots := roots.push name
    logInfo m!"OWNED_MODULE {moduleName} {data.constNames.size}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut pending := roots
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let some info := env.find? name | throwError "Missing closure constant {name}"
      if info.isUnsafe || info.isPartial then
        throwError "Unsafe or partial closure constant {name}"
      if info.isAxiom then
        unless allowed.contains name do
          throwError "Nonstandard closure axiom {name}"
        axioms := axioms.insert name
      let values := match info with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match info with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for dependency in structural do
        pending := pending.push dependency
      for expression in values.push info.type do
        for dependency in expression.getUsedConstants do
          pending := pending.push dependency
  logInfo m!"R3C_AUDIT4_PASS owned={roots.size} constants={seen.size} axioms={axioms.toList}"
