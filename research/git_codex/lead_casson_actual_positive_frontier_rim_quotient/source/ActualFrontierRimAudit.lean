import ActualFrontierRimSections
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualFrontier
open Lean Elab Command Set Metric Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (FullHandle)
open ActualStableStage (definingData)
open CassonDesignRealization.ArbitraryTree
open FiniteKinkPorts (outerRadius)
open GlobalSelfPlumbing (normalRadius)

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
  check ``originalBranchFiber_meets_normalRim `ActualFrontierRimFiber (← `(
    ∀ (T : LevelTree) (b : CassonGeometricControl.End T),
      ((actualRegions T).branchFiber b ∩ normalRim T).Nonempty))
  check ``positiveFrontier_eq_q_normalRim `ActualFrontierRimFiber (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T),
      (definingData T hT).positiveFrontier = (definingData T hT).q '' normalRim T))
  check ``defining_q_branchFiber_iff `ActualFrontierRimQuotient (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (b : CassonGeometricControl.End T) (x : FullHandle T),
      ((definingData T hT).q ((actualRegions T).branchPoint b) = (definingData T hT).q x ↔
        x ∈ (actualRegions T).branchFiber b)))
  check ``rimFrontierHomeomorph `ActualFrontierRimQuotient (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T),
      RimQuotient hT ≃ₜ (definingData T hT).positiveFrontier))
  check ``rimFrontierHomeomorph_read `ActualFrontierRimQuotient (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (x : normalRim T),
      (rimFrontierHomeomorph hT (Quot.mk (rimRelation hT) x)).val = (definingData T hT).q x.val))
  check ``nodeRimSectionHomeomorph `ActualFrontierRimSections (← `(
    ∀ (T : LevelTree) (d : ℕ) (v : Vertex T d),
      (closedBall (0 : ℂ) (outerRadius (T.kinkCount d v)) × sphere (0 : ℂ) normalRadius) ≃ₜ
        nodeRimSection T d v))
  check ``nodeRimSection_strict_nested `ActualFrontierRimSections (← `(
    ∀ (T : LevelTree) (d : ℕ) (v : Vertex T (d+1)),
      (Subtype.val : normalRim T → RootHandle T) ⁻¹' nodeRimSection T (d+1) v ⊆
        interior ((Subtype.val : normalRim T → RootHandle T) ⁻¹'
          nodeRimSection T d (T.children d v).1)))
  check ``originalBranchFiber_inter_rim_eq `ActualFrontierRimSections (← `(
    ∀ (T : LevelTree) (b : CassonGeometricControl.End T),
      ((actualRegions T).branchFiber b ∩ normalRim T) = ⋂ n, nodeRimSection T n (b.val n)))

  let owned := #[`ActualFrontierRimFiber, `ActualFrontierRimQuotient, `ActualFrontierRimSections]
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
      (`ActualRootRimObstruction, ``actualRegion_exists_rimPair),
      (`ActualRootRimObstruction, ``actualNode_normalRim_iff),
      (`ActualWholeChildCaps, ``range_cap_subset_unglued),
      (`ActualWholeChildNesting, ``isOpen_openBase),
      (`ActualWholeChildNesting, ``region_child_subset_openBase),
      (`ActualExplicitDefining, ``definingData),
      (`CorrectedRegions, ``CorrectedPresentation.definingData_limitSet_eq),
      (`CorrectedQuotient, ``CorrectedPresentation.definingDataQuotientComparison_q),
      (`ActualRetainedQuotient, ``CorrectedPresentation.definingQuotientT2),
      (`Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions, ``nodeEmbedding),
      (`Poincare4D.Freedman.Casson.TreeRealization.NestedDecomposition,
        ``CassonDecompositionEnds.Regions.exists_unique_branch)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualFrontierRimAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms positiveFrontier_eq_q_normalRim
#print axioms rimFrontierHomeomorph
#print axioms nodeRimSection_strict_nested
#print axioms originalBranchFiber_inter_rim_eq

end Poincare4D.ActualFrontier
