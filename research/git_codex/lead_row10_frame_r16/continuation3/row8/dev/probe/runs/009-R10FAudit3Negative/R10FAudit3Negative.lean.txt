import R10FCorrectedReturn
import R10FUnaryMitosis
import R10FUnaryPin
import R10FUnaryFork
import Lean

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace Poincare4D.R10FAudit3

open Set Topology
open Lean Elab Command
open scoped ContinuousMap Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open OriginalCountableMorseDecomposition Section10Skeleton
open PlacementContractR3 (Stage GeometricTower)
open PlacementContractR4 (SourcePlacementR4 CollarLiftR4)
open JointAssociation (unary)
open R10F.Corrected
open R10F.Unary

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Wrong Lean version {Lean.versionString}"
  let cwd ← liftIO IO.currentDir
  let scope := if cwd.fileName == some "probe" then cwd / ".." / ".." else cwd
  let hashes ← liftIO <| IO.Process.output {
    cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", "STATEMENT_FREEZE.sha256"],
    cwd := some (scope / ".." / "..") }
  unless hashes.exitCode == 0 do throwError "Accepted statement freeze failed {hashes.stdout}"

  let env := (← getEnv).setExporting false
  let origin (n m : Name) : CommandElabM Unit := do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing or wrong origin for {n}, expected {m}"
  let exactType (n m : Name) (stx : TSyntax `term) : CommandElabM Unit := do
    origin n m
    let some ci := env.find? n | throwError "Missing declaration {n}"
    unless (← liftTermElabM do
      let e ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasMVar then throwError "Unresolved expected type for {n}"
      Meta.isDefEq ci.type e) do
      throwError "Exact-type mismatch for {n}"
    logInfo m!"R10F3_EXACT_TYPE {n}"

  exactType ``row10Target_of_leaves `R10FCorrectedFrame (← `(
    ∀ {N : Type} [TopologicalSpace N] {Q : LevelTree} {F : FramedTower N Q}
      {hQ : CoreCassonTarget.NoTerminalVertices Q},
      Leaves F hQ → row10Target F hQ))
  exactType ``hasMarkedLift_iff `R10FCorrectedLift (← `(
    ∀ {N : Type} [TopologicalSpace N] {Q : LevelTree} {F : FramedTower N Q}
      {G : GeometricTower Q 5} (S : SourcePlacementR4 G),
      (∃ P : MarkedStageChoice F, Nonempty (CollarLiftR4 P.collar S)) ↔
        ∃ A : ClosedFrame F, LiftConditions A S))
  exactType ``Model.unary_wide_closedFrame `R10FCorrectedModel (← `(
    ∃ F : FramedTower (Stage unary 5) unary,
      F.cut = FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks unary) / 2 ∧
        Nonempty (ClosedFrame F)))
  exactType ``two_returns_same_tower `R10FCorrectedReturn (← `(
    ∀ {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace Euclidean4 X]
      [IsManifold 𝓘(ℝ, Euclidean4) ∞ X] {U : TopologicalSpace.Opens X}
      {R : OriginalRealization U} {S₀ S₁ : Set (W U)} {Q : LevelTree} {ρ : Request R S₀ S₁ Q}
      {S₀' : Set (W U)} {ρ' : Request R S₀' S₁ Q}
      (A : ReturnedChart ρ) (B : ReturnedChart ρ'),
      range ρ'.targetFrame.framed.intoLevel = range ρ.targetFrame.framed.intoLevel →
      range A.returned.chart ⊆ range ρ.targetFrame.framed.intoLevel ∧
      range B.returned.chart ⊆ range ρ.targetFrame.framed.intoLevel))

  exactType ``host_blockPin `R10FUnaryPin (← `(Thm51Rows34.R2.BlockPin host))
  exactType ``canonical_defining `R10FUnarySource (← `(R10F.DefinesActual R10F.Unary.data))
  exactType ``endPoint_not_mem_prefix `R10FUnarySource (← `(
    ∀ n : ℕ, endPoint ∉ range (finitePrefix n)))
  exactType ``shiftK_embedding `R10FUnaryQuotient (← `(
    ∀ d : ℕ, IsClosedEmbedding (shiftK d)))
  exactType ``no_shift_fork_overlap `R10FUnaryQuotient (← `(
    ∀ d : ℕ, ¬ ((shiftK d '' R10F.Unary.data.positiveFrontier) ∩
      R10F.Unary.data.positiveFrontier ⊆ range (finitePrefix 5))))
  exactType ``firstFork_commonStage_input `R10FUnaryFork (← `(
    ReadsCommonStage R10F.Unary.data topInto (Homeomorph.refl (Stage unary 5))))

  for n in #[``R10F.Corrected.Request, ``ActualFrame, ``FramedTower, ``MarkedStageChoice,
      ``Placement, ``RelativeOpenStandard] do origin n `R10FCorrectedRequest
  for n in #[``threading_of_leaves, ``Produced, ``ReturnedRequest.produced,
      ``TowerTube.returned] do origin n `R10FCorrectedReturn
  for n in #[``FullCollarBinding, ``relativeStandard_on_leaves] do origin n `R10FCorrectedFrame
  for n in #[``FirstMitosisPlacement, ``firstProtectedUpper, ``nativeUpperSix_package] do origin n `R10FUnaryMitosis
  for n in #[``firstSubTower_carrier, ``shiftStage_root_seam] do origin n `R10FUnaryTail
  for n in #[``first_right_seam, ``top_branch_prefix, ``top_package_agreement,
      ``firstSibling_marking] do origin n `R10FUnaryAssociation
  for n in #[``FirstMarkedSibling, ``FirstForkExtension, ``firstFork_overlap_iff] do
    origin n `R10FUnaryFork

  let owned := #[`R10FCorrectedRequest, `R10FCorrectedLift, `R10FCorrectedFrame,
    `R10FCorrectedReturn, `R10FCorrectedModel, `R10FUnarySource, `R10FUnaryTail,
    `R10FUnaryMitosis, `R10FUnaryPin, `R10FUnaryAssociation, `R10FUnaryQuotient, `R10FUnaryFork]
  let mut roots : Array Name := #[]
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing owned module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data for {m}"
    if data.constNames.isEmpty then throwError "No declarations in {m}"
    for n in data.constNames do
      origin n m
      let some ci := env.find? n | throwError "Missing owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Disallowed owned declaration {n}"
    roots := roots ++ data.constNames

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let excluded := #[`Poincare4D.ActualStableStage.definingData, `Poincare4D.PlacementContract.SBRetainedGeometry,
    `Poincare4D.PlacementContractR2.RetainedGeometry, `Poincare4D.H45.Threaded,
    `Poincare4D.PlacementContractR3.RawStageComparison,
    `Poincare4D.R10F.MarkedStageChoice, `Poincare4D.ThreadingContract.FramedTower,
    `Poincare4D.ThreadingContract.OpenCassonPlacement, `Poincare4D.H2R5PortBridge.PlacementInput,
    `Poincare4D.R10F.frontierIdentitySpecification, `Poincare4D.R10F.compactExtensionSpecification]
  let mut work := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    unless seen.contains n do
      seen := seen.insert n
      if excluded.contains n then throwError "Forbidden legacy or undecided dependency {n}"
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Disallowed transitive declaration {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for d in structural do
        unless seen.contains d do work := work.push d
      for e in values.push ci.type do
        for d in e.getUsedConstants do
          unless seen.contains d do work := work.push d

  for n in [``FullCollarBinding, ``ActualAlphaDesign.actualAlphaRecognition_holds,
      ``R10F.betaRecognitionR4_of_sphereControl,
      ``ActualMitosis.placedUpperSix_killsPi1, ``ActualMitosis.branchStep_killsPi1,
      ``ActualStableStage.definingData,
      ``FirstForkExtension.overlap] do
    unless seen.contains n do throwError "Missing intended dependency {n}"

  logInfo m!"R10F_AUDIT3_PASS owned={roots.size} closure={seen.size} axioms={axioms.toArray}"

end Poincare4D.R10FAudit3
