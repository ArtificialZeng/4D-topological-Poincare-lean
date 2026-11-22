import ActualMitosisUpperPaths
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualMitosis
open Lean Elab Command Set Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree
open PlacementContractR3 (Stage Spines stageMap blockIn physicalBoundary rootMark RootTorus lowerSpine)
open Thm51Rows34 (InternalTower)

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
  check ``upperSix `ActualMitosisUpperComponents (← `(
    ∀ (T : LevelTree) (_ : Vertex T 6), Set (Stage T 11)))
  check ``placedTruncation `ActualMitosisUpperComponents (← `(
    ∀ {Q T : LevelTree}, InternalTower Q 5 T 12 → ContinuousMap (Stage T 11) (Stage Q 5)))
  check ``placedUpperSix `ActualMitosisUpperComponents (← `(
    ∀ {Q T : LevelTree}, InternalTower Q 5 T 12 → Vertex T 6 → Set (Stage Q 5)))
  check ``iUnion_upperSix `ActualMitosisUpperComponents (← `(
    ∀ (T : LevelTree), (⋃ v, upperSix T v) = upperSixAll T))
  check ``iUnion_placedUpperSix `ActualMitosisUpperComponents (← `(
    ∀ {Q T : LevelTree} (I : InternalTower Q 5 T 12),
      (⋃ v, placedUpperSix I v) = placedTruncation I '' upperSixAll T))
  check ``isCompact_placedUpperSix `ActualMitosisUpperComponents (← `(
    ∀ {Q T : LevelTree} (I : InternalTower Q 5 T 12) (v : Vertex T 6),
      IsCompact (placedUpperSix I v)))
  check ``pairwise_disjoint_placedUpperSix `ActualMitosisUpperComponents (← `(
    ∀ {Q T : LevelTree} (I : InternalTower Q 5 T 12),
      Pairwise (fun v w : Vertex T 6 => Disjoint (placedUpperSix I v) (placedUpperSix I w))))
  check ``placedUpperSix_avoids_boundary `ActualMitosisUpperComponents (← `(
    ∀ {Q T : LevelTree} (I : InternalTower Q 5 T 12) (v : Vertex T 6),
      Disjoint (placedUpperSix I v) (physicalBoundary Q 5)))
  check ``placedUpperSix_avoids_protected_spines `ActualMitosisUpperComponents (← `(
    ∀ {Q T : LevelTree} (I : InternalTower Q 5 T 12) (S : Spines Q 5) (D : Spines T 12),
      I.Agreement S D 3 (by decide) (by decide) → ∀ v : Vertex T 6,
      Disjoint (placedUpperSix I v) (lowerSpine S ⟨3, by decide⟩)))
  check ``isPathConnected_placedUpperSix `ActualMitosisUpperPaths (← `(
    ∀ {Q T : LevelTree} (I : InternalTower Q 5 T 12) (v : Vertex T 6),
      IsPathConnected (placedUpperSix I v)))
  check ``connectedComponentIn_placedUpperSix `ActualMitosisUpperPaths (← `(
    ∀ {Q T : LevelTree} (I : InternalTower Q 5 T 12) (v : Vertex T 6) {x : Stage Q 5},
      x ∈ placedUpperSix I v →
      connectedComponentIn (placedTruncation I '' upperSixAll T) x = placedUpperSix I v))

  let owned := #[`ActualMitosisUpperComponents, `ActualMitosisUpperPaths]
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
      (`R34Row4, ``InternalTower.root_eq),
      (`R34Row4, ``InternalTower.boundary_meet),
      (`R34Row4, ``InternalTower.Agreement),
      (`CorrectedStageR3, ``stageMap),
      (`CorrectedStageR3, ``blockIn),
      (`CorrectedStageR3, ``rootMark),
      (`CorrectedStageR3, ``physicalBoundary),
      (`Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions, ``region_nested),
      (`Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions, ``disjoint_regions),
      (`Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps, ``outer_not_mem_cap),
      (`Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockCover,
        ``InfiniteCorrected.block_not_mem_two_levels),
      (`Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockRelation,
        ``InfiniteCorrected.adjacent_block_equal_iff)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualMitosisUpperAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms placedUpperSix_avoids_boundary
#print axioms placedUpperSix_avoids_protected_spines
#print axioms connectedComponentIn_placedUpperSix

end Poincare4D.ActualMitosis
