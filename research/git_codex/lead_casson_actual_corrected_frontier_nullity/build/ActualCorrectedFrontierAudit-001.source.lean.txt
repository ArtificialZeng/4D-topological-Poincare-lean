import ActualCorrectedStageKill
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualCorrectedFrontier
open Lean Elab Command Set
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex)
open PlacementContractR3 (Stage stageMap blockIn)
open FiniteKinkMarkedAttachment (parentInclusion childInclusion)
open AdjunctionGroupGeneration
open CoreCassonTarget (NoTerminalVertices)
open ActualStableStage (definingData)
open ActualSBDefining (Exterior)
open CassonDesignRealization.ArbitraryTree (actualFiniteModel)

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let check (n m : Name) (stx : TSyntax `term) : CommandElabM Unit := do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {n}"
    let some ci := env.find? n | throwError "Missing declaration {n}"
    unless (← liftTermElabM do
      let expected ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      Meta.isDefEq ci.type expected) do
      throwError "Exact type mismatch for {n}: {ci.type}"
    logInfo m!"EXACT_TYPE_PASS {n}"
  check ``childDisk `ActualCorrectedFrontierNullity (← `(
    ∀ (T : LevelTree) (d : ℕ), Vertex T (d+1) → C(ClosedCell 2,Stage T (d+1))))
  check ``childDisk_at_port_boundary `ActualCorrectedFrontierNullity (← `(
    ∀ (T : LevelTree) (d : ℕ) (a : PortIndex T d) (s : CellBoundary 2),
      childDisk T d ((T.children d).symm a) (cellBoundaryInclusion 2 s) =
        stageMap T (Nat.le_succ d) (blockIn T d d le_rfl a.1
          (FiniteKinkGeneratorTubes.coreCircle (T.sign d a.1) a.2
            (BoundaryTubeMarking.boundaryCircleHomeomorph s)))))
  check ``frontierBlock_nullhomotopic `ActualCorrectedFrontierNullity (← `(
    ∀ (T : LevelTree) (d : ℕ) (v : Vertex T d),
      ((stageMap T (Nat.le_succ d)).comp (blockIn T d d le_rfl v)).Nullhomotopic))
  check ``frontierBlock_killsPi1 `ActualCorrectedFrontierNullity (← `(
    ∀ (T : LevelTree) (d : ℕ) (v : Vertex T d),
      KillsPi1 ((stageMap T (Nat.le_succ d)).comp (blockIn T d d le_rfl v))))
  check ``old_eq_child_iff `ActualCorrectedStageAdjunction (← `(
    ∀ (T : LevelTree) (d : ℕ) (x : Stage T d) (w : Vertex T (d+1))
        (q : FiniteKinkPlumbing.Space (T.sign (d+1) w)),
      stageMap T (Nat.le_succ d) x = blockIn T (d+1) (d+1) le_rfl w q ↔
        ∃ a : FiniteKinkPorts.OuterTorus (T.kinkCount (d+1) w),
          x = attaching T d w a ∧ q = FiniteCorrectedOuterMark.correctedMark (T.sign (d+1) w) a))
  check ``successorHomeomorph `ActualCorrectedStageAdjunction (← `(
    ∀ (T : LevelTree) (d : ℕ),
      FiniteKinkMarkedAttachment.Space (T.sign (d+1)) (reparamAttach T d) ≃ₜ Stage T (d+1)))
  check ``successorHomeomorph_parent `ActualCorrectedStageAdjunction (← `(
    ∀ (T : LevelTree) (d : ℕ) (x : Stage T d),
      successorHomeomorph T d (parentInclusion (T.sign (d+1)) (reparamAttach T d) x) =
        stageMap T (Nat.le_succ d) x))
  check ``successorHomeomorph_child `ActualCorrectedStageAdjunction (← `(
    ∀ (T : LevelTree) (d : ℕ) (w : Vertex T (d+1))
        (p : FiniteKinkPlumbing.Space (T.sign (d+1) w)),
      successorHomeomorph T d (childInclusion (T.sign (d+1)) (reparamAttach T d) w p) =
        blockIn T (d+1) (d+1) le_rfl w p))
  check ``stageMap_zero_nullhomotopic `ActualCorrectedStageKill (← `(
    ∀ (T : LevelTree), (stageMap T (Nat.le_succ 0)).Nullhomotopic))
  check ``stageMap_killsPi1 `ActualCorrectedStageKill (← `(
    ∀ (T : LevelTree) (d : ℕ), KillsPi1 (stageMap T (Nat.le_succ d))))
  check ``mappedLoop_nullhomotopic `ActualCorrectedStageKill (← `(
    ∀ (T : LevelTree) (d : ℕ) (x : Stage T d) (p : Path x x),
      (p.map (stageMap T (Nat.le_succ d)).continuous).Homotopic
        (Path.refl (stageMap T (Nat.le_succ d) x))))
  check ``exteriorStep `ActualCorrectedStageKill (← `(
    ∀ (T : LevelTree) (hT : NoTerminalVertices T) (d : ℕ),
      C(Exterior T d,Exterior T (d+1))))
  check ``finiteModel_step_killsPi1 `ActualCorrectedStageKill (← `(
    ∀ (T : LevelTree) (hT : NoTerminalVertices T) (d : ℕ),
      KillsPi1 (exteriorStep T hT d)))
  check ``finiteModel_step_val `ActualCorrectedStageKill (← `(
    ∀ (T : LevelTree) (hT : NoTerminalVertices T) (d : ℕ) (x : Exterior T d),
      (exteriorStep T hT d x).val = x.val))

  let owned := #[`ActualCorrectedFrontierNullity, `ActualCorrectedStageAdjunction, `ActualCorrectedStageKill]
  let mut roots : Array Name := #[]
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "Missing owned declarations in {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected declaration origin {n}"
      let some ci := env.find? n | throwError "Unresolved owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
    roots := roots ++ data.constNames
    logInfo m!"OWNED_MODULE {m} declarations={data.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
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
        unless seen.contains d do pending := pending.push d
      for e in values.push ci.type do
        for d in e.getUsedConstants do
          unless seen.contains d do pending := pending.push d
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  for (m,n) in #[
      (`CorrectedStageR3, ``PlacementContractR3.stageSet),
      (`CorrectedStageR3, ``blockIn),
      (`CorrectedStageR3, ``stageMap),
      (`ActualExplicitDefining, ``definingData),
      (`ActualExplicitDefining, ``ActualStableStage.finiteModel_val),
      (`ActualWholeChildFiniteModel, ``actualFiniteModel),
      (`ActualWholeChildNesting, ``CassonDesignRealization.ArbitraryTree.region_child_subset_openBase),
      (`Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions,
        ``CassonDesignRealization.ArbitraryTree.node_trace),
      (`Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions,
        ``CassonDesignRealization.ArbitraryTree.disjoint_regions),
      (`Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps,
        ``CassonDesignRealization.ArbitraryTree.block_outer),
      (`Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockRelation,
        ``CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff),
      (`Poincare4D.FiniteOuterCoordinates, ``FiniteOuterCoordinates.coreDisk_boundary),
      (`Poincare4D.FiniteOuterCoordinates, ``FiniteOuterCoordinates.torusCoordinates_core),
      (`Poincare4D.FiniteCorrectedOuterMark, ``FiniteCorrectedOuterMark.correctedMark_center),
      (`Poincare4D.ExplicitFiniteGeneratorTubes, ``ExplicitFiniteGeneratorTubes.coreCircle_eq_original),
      (`Poincare4D.FiniteTubeGeneratorHomotopy, ``FiniteKinkTubeGenerators.centerCircle_homotopic_canonicalCircle),
      (`Poincare4D.FinitePositiveGenerators, ``FiniteKinkFundamentalGroup.actual_circle_factorization),
      (`Poincare4D.FinitePinchedNullity, ``FinitePinchedNullity.nullhomotopic_of_circle_nullhomotopic),
      (`Poincare4D.FiniteAdjunctionGroupGeneration, ``killsPi1_finiteMarkedAttachment)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  for n in #[`Poincare4D.BranchingWholeStageKill.step_killsPi1,
      `Poincare4D.BranchingTowerConnectivity.frontierNode_successor_nullhomotopic] do
    if seen.contains n then throwError "Unexpected proof from the earlier branching carrier {n}"
  logInfo m!"ActualCorrectedFrontierAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms frontierBlock_nullhomotopic
#print axioms successorHomeomorph
#print axioms stageMap_killsPi1
#print axioms finiteModel_step_killsPi1

end Poincare4D.ActualCorrectedFrontier
