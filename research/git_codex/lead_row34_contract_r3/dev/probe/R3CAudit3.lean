import R3CAudit2
import R3CB4ArcBoundary
import R3CB4EuclideanRegular
import R3CB4PassageModel
import R3CB4CoincidentModel
import R3CB4PositiveDescent
import R3CB4TwoPortRead
import R3CB4SmoothingWindows
import R3CB4WholeTrack
import R3CB5MarkedRead
import R3CB5StagePaste
import R3CB5RootContact
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.Row34R3
open Set Topology Thm51Rows34 PlacementContractR3
open FiniteBranchingPlumbingTower (PortIndex)

example : B4InitialConfigurationTarget := b4InitialConfigurationTarget_holds
example : B4WeakWhitneyStepTarget → lemma31MovesTarget := lemma31MovesTarget_of_weakStep
example : geometricDualNegligibleTarget := geometricDualNegligibleTarget_holds

example : (extendedCoreSet SmoothStageLead.unaryTree b4PinnedUnaryPort).Nonempty :=
  extendedCoreSet_nonempty _ _

example : BlockPin b4PinnedUnary ∧
    Nonempty (FiniteBranchingPlumbingTower.PortIndex SmoothStageLead.unaryTree 1) :=
  b4PinnedUnary_has_port

example :
    let Q := SmoothStageLead.unaryTree
    ∃ U : PortIndex Q 1 → Set (Complement Q),
      ∀ a, IsOpen (U a) ∧ (U a ∩ literalCore Q a).Nonempty := by
  classical
  let Q := SmoothStageLead.unaryTree
  have hl (a : PortIndex Q 1) : (literalCore Q a).Nonempty := by
    obtain ⟨x,hx⟩ := extendedCoreSet_nonempty Q a
    have h : x ∉ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
      rw [extendedCoreSet_read] at hx
      exact hx.2
    exact ⟨⟨x,h⟩,hx⟩
  choose x hx using hl
  obtain ⟨U,hU,_,_⟩ := literalCore_smoothing_windows Q (fun a => {x a}) (fun _ => univ)
    (fun _ => isCompact_singleton) (fun a => singleton_subset_iff.mpr (hx a))
    (fun _ => isOpen_univ) (fun _ => subset_univ _)
  exact ⟨U,fun a => ⟨(hU a).1,⟨x a,(hU a).2.1 (mem_singleton _),hx a⟩⟩⟩

example : Nonempty {G : GeometricTower B4Model.twoPortTree 2 // BlockPin G} :=
  pinnedTower_nonempty _ _ B4Model.twoPort_low

example : B4PassageModel.sourceCrossing false ≠ B4PassageModel.sourceCrossing true :=
  B4PassageModel.crossing_ne

example (b : Bool) :
    B4PassageModel.movingSheet (B4PassageModel.sourceCrossing b) ∈ B4PassageModel.stationarySheet :=
  B4PassageModel.crossing_incidence b

example : IsCompact B4Model.movedCores.spine := B4Model.movedCores.spine_isCompact

example : IsProperMap B4Model.compactPatchModel.gluedTrack :=
  B4Model.compactPatchModel_jointlyProper

example : (B5.ThirdStagePlacement.canonical SmoothStageLead.unaryTree).paste =
    ContinuousMap.id _ := B5.ThirdStagePlacement.canonical_paste _

end Poincare4D.Row34R3

open Lean Elab Command in
run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let root := "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_row34_contract_r3"
  for manifest in #["STATEMENT_FREEZE_R3.sha256", "STATEMENT_FREEZE_B4_B5.sha256",
      "R3CAudit3-sources.sha256"] do
    let check ← IO.Process.output {
      cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", manifest], cwd := some root
    }
    unless check.exitCode == 0 do
      throwError "Source fingerprint mismatch {manifest}: {check.stdout} {check.stderr}"
  let env := (← getEnv).setExporting false
  unless (env.getModuleIdx? `R3CAudit2).isSome do
    throwError "Missing continuation 2 audit"
  let mut roots : Array Name := #[]
  for moduleName in #[`R3CB4CoreBoundary, `R3CB4ExtendedCore, `R3CB4Initial,
      `R3CB4WhitneyDisk, `R3CB4PlanarArc, `R3CB4SourceArcs, `R3CB4ArcBoundary,
      `R3CB4WhitneyPassage, `R3CB4ClearedStep, `R3CB4EuclideanRegular, `R3CB4PassageModel,
      `R3CB4CoincidentModel, `R3CB4InitialCrossings, `R3CB4PositiveDescent, `R3CB4TwoPortRead,
      `R3CB4SmoothingWindows, `R3CB4WholeTrack, `R3CB5LowerGerm, `R3CB5SimultaneousPatches, `R3CB5MarkedRead,
      `R3CB5StagePaste, `R3CB5RootContact] do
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
  logInfo m!"R3C_AUDIT3_PASS owned={roots.size} constants={seen.size} axioms={axioms.toList}"
