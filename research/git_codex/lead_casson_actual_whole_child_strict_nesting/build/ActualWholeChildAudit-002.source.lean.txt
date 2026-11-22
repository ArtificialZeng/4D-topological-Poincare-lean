import ActualWholeChildFiniteModel
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.CassonDesignRealization.ArbitraryTree
open Lean Elab Command Set FiniteBranchingPlumbingTower
open PlacementContractR3 (FullHandle SBDefiningData)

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
  check ``wholeChildStrictNesting_holds `ActualWholeChildNesting (← `(
    ∀ (T : LevelTree) (d : ℕ) (v : Vertex T (d+1)),
      (region T (d+1) v : Set (FullHandle T)) ⊆
        interior (region T d (CassonGeometricControl.parent T d v))))
  check ``definingRegion_eq_original `ActualWholeChildTarget (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T (n+1)),
      (CorrectedPresentation.definingRegion T n v : Set (FullHandle T)) = region T (n+1) v))
  check ``definingRegion_eq_correctedData `ActualWholeChildTarget (← `(
    ∀ (T : LevelTree), (CorrectedPresentation.topologicalData T).region =
      CorrectedPresentation.definingRegion T))
  check ``definingRegionsStrictNesting_holds `ActualWholeChildNesting (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T (n+2)),
      CorrectedPresentation.definingRegion T (n+1) v ⊆
        interior (CorrectedPresentation.definingRegion T n (T.children (n+1) v).1)))
  check ``SBDefiningData.nested `PlacementGeometryR3 (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T) (n : ℕ) (v : Vertex T (n+2)),
      D.region (n+1) v ⊆ interior (D.region n (T.children (n+1) v).1)))

  check ``interior_region_succ `ActualWholeChildInterior (← `(
    ∀ (T : LevelTree) (d : ℕ) (v : Vertex T (d+1)),
      interior (region T (d+1) v) = openBase T (d+1) v))
  check ``stageSet_eq_definingComplement `ActualWholeChildFiniteModel (← `(
    ∀ (T : LevelTree) (n : ℕ), PlacementContractR3.stageSet T n =
      {x : FullHandle T | x ∉ ⋃ v, interior (CorrectedPresentation.definingRegion T n v)}))
  check ``actualFiniteModel `ActualWholeChildFiniteModel (← `(
    ∀ (T : LevelTree) (n : ℕ), PlacementContractR3.Stage T n ≃ₜ
      {x : FullHandle T | x ∉ ⋃ v, interior (CorrectedPresentation.definingRegion T n v)}))
  check ``actualFiniteModel_coherent `ActualWholeChildFiniteModel (← `(
    ∀ (T : LevelTree) (n : ℕ) (x : PlacementContractR3.Stage T n),
      (actualFiniteModel T (n+1) (PlacementContractR3.stageMap T (Nat.le_succ n) x)).val =
        (actualFiniteModel T n x).val))
  check ``actualFiniteModel_root `ActualWholeChildFiniteModel (← `(
    ∀ (T : LevelTree) (n : ℕ) (a : PlacementContractR3.RootTorus T),
      (actualFiniteModel T n (PlacementContractR3.rootMark T n a)).val =
        PlacementContractR3.standardMark (CoreCassonTarget.rootKinks T) a))
  check ``SBDefiningData.finiteModel `PlacementGeometryR3 (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T) (n : ℕ), PlacementContractR3.Stage T n ≃ₜ
      {x : FullHandle T | x ∉ ⋃ v, interior (D.region n v)}))

  let owned := #[`ActualSignedCoface, `ActualWholeChildTarget, `ActualWholeChildCaps,
    `ActualWholeChildNesting, `ActualWholeChildInterior, `ActualWholeChildFiniteModel]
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
      (`ActualSignedCoface, ``ActualSignedRamifiedDesignBridge.isOpen_childPoint_image),
      (`ActualSignedCoface, ``ActualSignedRamifiedDesignBridge.cap_eq_finitePair_childPoint),
      (`Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps, ``outer_not_mem_cap),
      (`Poincare4D.Freedman.Casson.TreeRealization.ArbitraryChildReplacement,
        ``CassonMarkedFamily.Arbitrary.baseRescale),
      (`Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions, ``nodeEmbedding),
      (`CorrectedPresentationTarget, ``CorrectedPresentation.definingRegion),
      (`CorrectedRegions, ``CorrectedPresentation.topologicalData),
      (`Poincare4D.FiniteKinkBoundaryAtlas, ``FiniteKinkBoundary.chosenChart_normal_zero_iff),
      (`Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions, ``node_overlap),
      (`Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions, ``node_trace),
      (`CorrectedStageR3, ``PlacementContractR3.stageSet)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualWholeChildAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms wholeChildStrictNesting_holds
#print axioms definingRegionsStrictNesting_holds
#print axioms interior_region_succ
#print axioms actualFiniteModel

end Poincare4D.CassonDesignRealization.ArbitraryTree
