import ActualRetainedDensity
import ActualRetainedRegularInclusion
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.CorrectedPresentation
open Lean Elab Command Set Topology DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (SBDefiningData rootOpen OpenTorus)
open ActualStableStage (definingData finiteChart)
open CoreCassonTarget (NoTerminalVertices rootKinks)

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
  check ``rootOpen_stableFinitePoint `ActualRetainedRootMark (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T), D.region = definingRegion T →
      ∀ (n : ℕ) (a : OpenTorus (rootKinks T)), D.stableFinitePoint n (rootOpen T n a)))
  check ``root_openAttaching_mem `ActualRetainedRootMark (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T), D.region = definingRegion T →
      ∀ (a : OpenTorus (rootKinks T)), D.openAttaching a ∈ D.Retained))
  check ``actual_retained_dense `ActualRetainedDensity (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T), D.region = definingRegion T →
      DenseRange (Subtype.val : D.Retained → D.K)))
  check ``actualEndRepresentative `ActualRetainedDensity (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T), D.region = definingRegion T → D.limitSet))
  check ``actual_retained_regular `ActualRetainedRegularInclusion (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (x : (definingData T hT).Retained),
      x.val ∈ actualRegularLocus (definingData T hT)))
  check ``finiteChartIntoQuotient `ActualRetainedRegularInclusion (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (n : ℕ)
      (_c : (definingData T hT).FiniteChart n),
      OpenPartialHomeomorph (EuclideanHalfSpace 4) (definingData T hT).K))
  check ``finiteChartIntoQuotient_value `ActualRetainedRegularInclusion (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (n : ℕ)
      (c : (definingData T hT).FiniteChart n) (p : EuclideanHalfSpace 4),
      finiteChartIntoQuotient hT n c p = (finiteChart hT n c p).val))
  let owned := #[`ActualRetainedRootMark, `ActualRetainedDensity, `ActualRetainedRegularInclusion]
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
      (`ActualExplicitDefining, ``ActualStableStage.definingData),
      (`ActualStableChartTransport, ``finiteChart),
      (`ActualStableStageCompat, ``ActualStableStage.retainedChart_cover),
      (`ActualRetainedQuotient, ``mem_retained_iff_raw),
      (`ActualRetainedStableBoundary, ``actual_stableFinitePoint_iff),
      (`CorrectedQuotient, ``quotient_region_basis),
      (`CorrectedCarrier, ``quotient_mem_end_iff),
      (`Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockCover,
        ``CassonDesignRealization.ArbitraryTree.InfiniteCorrected.block_not_mem_two_levels),
      (`Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps,
        ``CassonDesignRealization.ArbitraryTree.outer_not_mem_cap)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualRetainedBoundaryAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms rootOpen_stableFinitePoint
#print axioms actual_retained_dense
#print axioms actualEndRepresentative
#print axioms actual_retained_regular

end Poincare4D.CorrectedPresentation
