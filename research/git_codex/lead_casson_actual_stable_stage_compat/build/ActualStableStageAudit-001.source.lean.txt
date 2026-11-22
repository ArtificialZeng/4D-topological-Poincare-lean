import ActualStableStageCompat
import ActualStableLocalDiffeo
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualStableStage
open Lean Elab Command Set
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open PlacementContractR3 (SBDefiningData Stage stageMap rootMark RootTorus standardMark)
open CorrectedPresentation SmoothStageLead
open CassonDesignRealization.ArbitraryTree (actualFiniteModel)

example (T : LevelTree) (hT : NoTerminalVertices T) (n : ℕ) (a : RootTorus T) :
    ((definingData T hT).finiteModel n (rootMark T n a)).val = standardMark (rootKinks T) a :=
  (definingData T hT).finite_root n a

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
  check ``definingData `ActualExplicitDefining (← `(
    ∀ (T : LevelTree), NoTerminalVertices T → SBDefiningData T))
  check ``region_eq `ActualExplicitDefining (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T), (definingData T hT).region = definingRegion T))
  check ``finiteModel_eq `ActualExplicitDefining (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (n : ℕ),
      (definingData T hT).finiteModel n = actualFiniteModel T n))
  check ``smoothStage_eq `ActualExplicitDefining (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (n : ℕ),
      (definingData T hT).smoothStage n = ActualExplicitSeam.smoothStage T n))
  check ``stable_iff `ActualExplicitDefining (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (n : ℕ) (x : Stage T n),
      (definingData T hT).stableFinitePoint n x ↔ x ∈ stableDomain hT n n))
  check ``seamLocus_stageMap_iff `ActualStableStageCharts (← `(
    ∀ {T : LevelTree} {n m : ℕ} (hT : NoTerminalVertices T) (h : n ≤ m) {x : Stage T n},
      x ∈ stableDomain hT n n → (stageMap T h x ∈ seamLocus T m ↔ x ∈ seamLocus T n)))
  check ``MatchedCharts.image_source `ActualStableStageCharts (← `(
    ∀ {T : LevelTree} {n m : ℕ} {hT : NoTerminalVertices T} {h : n ≤ m} (c : MatchedCharts hT h),
      stageMap T h '' (c.old.source ∩ stableDomain hT n n) = c.new.source ∩ stableDomain hT n m))
  check ``MatchedCharts.inverse_eq `ActualStableStageCharts (← `(
    ∀ {T : LevelTree} {n m : ℕ} {hT : NoTerminalVertices T} {h : n ≤ m} (c : MatchedCharts hT h) {y : H4},
      y ∈ c.old.target → c.old.symm y ∈ stableDomain hT n n →
        stageMap T h (c.old.symm y) = c.new.symm y))
  check ``MatchedCharts.localDiffeo `ActualStableLocalDiffeo (← `(
    ∀ {T : LevelTree} {n m : ℕ} {hT : NoTerminalVertices T} {h : n ≤ m}, MatchedCharts hT h →
      letI := (ActualExplicitSeam.smoothStage T n).charts
      letI := (ActualExplicitSeam.smoothStage T m).charts
      PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (Stage T n) (Stage T m) ∞))
  check ``MatchedCharts.localDiffeo_target `ActualStableLocalDiffeo (← `(
    ∀ {T : LevelTree} {n m : ℕ} {hT : NoTerminalVertices T} {h : n ≤ m} (c : MatchedCharts hT h),
      c.localDiffeo.target = c.new.source ∩ stableDomain hT n m))
  check ``MatchedCharts.localDiffeo_apply `ActualStableLocalDiffeo (← `(
    ∀ {T : LevelTree} {n m : ℕ} {hT : NoTerminalVertices T} {h : n ≤ m}
        (c : MatchedCharts hT h) {x : Stage T n},
      x ∈ c.localDiffeo.source → c.localDiffeo x = stageMap T h x))
  check ``stable_localDiffeo `ActualStableLocalDiffeo (← `(
    ∀ {T : LevelTree} {n m : ℕ} (hT : NoTerminalVertices T) (h : n ≤ m) (x : Stage T n),
      (definingData T hT).stableFinitePoint n x → ∃ c : MatchedCharts hT h, x ∈ c.localDiffeo.source))
  check ``finiteChart_source `ActualStableChartTransport (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (n : ℕ) (e : (definingData T hT).FiniteChart n),
      (finiteChart hT n e).source =
        {p | p ∈ e.val.target ∧ (definingData T hT).stableFinitePoint n (e.val.symm p)}))
  check ``finiteChart_value `ActualStableChartTransport (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (n : ℕ) (e : (definingData T hT).FiniteChart n) (p : H4),
      p ∈ (finiteChart hT n e).source →
        (finiteChart hT n e p).val = (definingData T hT).finitePoint n (e.val.symm p)))
  check ``retainedChart_compat `ActualStableStageCompat (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (n m : ℕ) (e : (definingData T hT).FiniteChart n)
      (f : (definingData T hT).FiniteChart m),
      Compat (retainedChart hT n e) (retainedChart hT m f)))
  check ``retainedCharts_atlas `ActualStableStageCompat (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T),
      (retainedCharts hT).atlas = ⋃ n, range (fun e => (finiteChart hT n e).symm)))
  check ``retainedManifold `ActualStableStageCompat (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T), letI := retainedCharts hT
      IsManifold (𝓡∂ 4) ∞ (definingData T hT).Retained))

  let owned := #[`ActualExplicitDefining, `ActualStableStageCharts, `ActualStableLocalDiffeo,
    `ActualStableChartTransport, `ActualStableStageCompat]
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
      (`PlacementGeometryR3, ``SBDefiningData),
      (`CorrectedStageR3, ``stageMap),
      (`ActualSBDefiningData, ``ActualSBDefining.actualSBDefiningData),
      (`ActualWholeChildFiniteModel, ``actualFiniteModel),
      (`ActualRetainedStableBoundary, ``actual_stableFinitePoint_iff),
      (`ActualRetainedStableCover, ``actual_stableFinitePoint_cover),
      (`ActualRetainedStableConsumer, ``actual_finitePoint_embedding),
      (`ActualExplicitSeamAtlas, ``ActualExplicitSeam.smoothStage),
      (`ActualSeamChartOverlap, ``ActualExplicitSeam.rounded_apply_lift),
      (`ActualSeamChartOverlap, ``ActualExplicitSeam.stageMap_mem_rounded_source_iff),
      (`SBA5BaseR3, ``SBA5.BaseR3.rawFamily),
      (`SBA5BaseR2, ``SBA5.BaseR2.baseChart),
      (`SBA5AtlasTransport, ``SBA5.transport_compat),
      (`ChartFamily, ``compat_of_local),
      (`Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockCover,
        ``CassonDesignRealization.ArbitraryTree.InfiniteCorrected.antitone_levelSet),
      (`Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps,
        ``CassonDesignRealization.ArbitraryTree.outer_not_mem_cap)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualStableStageAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms definingData
#print axioms stable_localDiffeo
#print axioms retainedChart_compat
#print axioms retainedManifold

end Poincare4D.ActualStableStage
