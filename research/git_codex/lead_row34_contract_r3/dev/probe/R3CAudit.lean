import R3CInhabit
import R3CB4Reduction
import VAXRow3
import VAXCollars
import VAAWedgeAnalytic
import Lean

set_option autoImplicit false

namespace Poincare4D.Row34R3
open Thm51Rows34
open PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

example : a9Target → lemma31Target → towerNeighbourhoodTarget → Row4Design.theorem41Strong :=
  theorem41Strong_of

example : Row4Design.theorem41Strong → subTowerTarget → graftTarget → graftPi1Target →
    Row4Design.theorem42Strong := theorem42Strong_of

example : restrictTowerTarget → collarChainTarget → triangularStageTarget → addendumFiveTarget →
    Row4Design.theorem43Strong := theorem43Strong_of

example : Row4Design.theorem43Strong → subTowerTarget → graftTarget → addendumSevenTarget →
    Row4Design.theorem44Strong := theorem44Strong_of

example : a9Target → lemma31MovesTarget → geometricDualNegligibleTarget → towerNeighbourhoodTarget →
    subTowerTarget → graftTarget → graftPi1Target → restrictTowerTarget → Row4Design.embeddedShadowStrong →
    collarCorrectionTarget → collarChainStepTarget → triangularStageTarget → addendumFiveTarget →
    addendumSevenTarget → R2.theorem41Target ∧ R2.theorem42Target ∧ R2.theorem43Target ∧
      R2.theorem44Target ∧ R2.embeddedShadowTarget ∧ cleanCollarTarget := row4_of_leaves

example : secondMeridianNullTarget := R2.r2_secondMeridianNullTarget_holds
example : lowSpinePi1Target := R2.r2_lowSpinePi1Target_holds
example : torusOffTarget := R2.r2_torusOffTarget_holds
example : row3OutputTarget := R2.r2_row3OutputTarget_holds
example : SimplePointChartsTarget → DualPointChartsTarget → DoublePointChartsTarget →
    geometricDualNegligibleTarget := geometricDualNegligibleTarget_of_localCharts

example : subTowerTarget := subTowerTarget_holds
example : restrictTowerTarget := restrictTowerTarget_holds

example : ¬ R2.torusTransverseOnceTarget := VAX.not_torusTransverseOnceTarget
example : ¬ R2.row3AlgebraicDualTarget := VAX.not_row3AlgebraicDualTarget
example : ¬ Row4Design.a9Target := VAX.not_a9Target
example : ¬ R2.cleanCollarTarget := VAX.not_cleanCollarTargetR2
example : ¬ Row4Design.collarChainTarget := VAX.not_collarChainTarget

example {Q T : LevelTree} (S : SmoothStage Q 3) (I : InternalTower Q 3 T 3) (a : PortIndex Q 3) :
    Nonempty (CollarTorusPush I (distinguishedTorus Q 3 3 le_rfl a.1 a.2)) :=
  ⟨actualCollarTorusPush S I a⟩

example {Q T : LevelTree} {S : SmoothStage Q 3} {I : InternalTower Q 3 T 3}
    (C : ImmersedCleanCollar S I) : Nonempty (PortCollar S I Q id) :=
  ⟨PortCollar.ofFirst C⟩

end Poincare4D.Row34R3

open Lean Elab Command in
run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let root := "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_row34_contract_r3"
  let check ← IO.Process.output {
    cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", "STATEMENT_FREEZE_R3.sha256"],
    cwd := some root
  }
  unless check.exitCode == 0 do
    throwError "R3 statement freeze mismatch {check.stdout} {check.stderr}"
  let env := (← getEnv).setExporting false
  unless (env.getModuleIdx? `R3CStatements).isSome do
    throwError "Missing R3 statement entry point"
  let mut roots : Array Name := #[]
  for moduleName in #[`R3CRow3, `R3CCollars, `R3CGraft, `R3CAssembly, `R3CGraftInhabit,
      `R3CInwardWitness, `R3CRadialTrack, `R3CCollarPushWitness, `R3CBoundaryDome, `R3CInhabit,
      `R3CB4Charts, `R3CB4Reduction] do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {moduleName}"
    if data.constNames.isEmpty then
      throwError "Empty module {moduleName}"
    for name in data.constNames do
      unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected owned origin {name}"
      let some info := env.find? name | throwError "Missing owned constant {name}"
      if info.isAxiom || info.isUnsafe || info.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unaccepted owned constant {name}"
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
  logInfo m!"R3C_AUDIT_PASS owned={roots.size} constants={seen.size} axioms={axioms.toList}"
