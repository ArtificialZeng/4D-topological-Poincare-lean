import ActualOffLimitRetainedSmooth
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualOffLimitStage
open Lean Elab Command Set Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (SBDefiningData Stage stageMap SmoothEmbedding4)
open ActualStableStage (definingData retainedCharts)
open CorrectedPresentation SmoothStageLead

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
  check ``q_mem_offLimit_iff `ActualOffLimitStageDomain (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (x : PlacementContractR3.FullHandle T),
      (definingData T hT).q x ∈ offLimit hT ↔ x ∉ (definingData T hT).limitSet))
  check ``isOpen_offLimit `ActualOffLimitStageDomain (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T), IsOpen (offLimit hT)))
  check ``stageMap_succ_mem_offStageDomain `ActualOffLimitStageDomain (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (n : ℕ) (x : Stage T n),
      stageMap T (Nat.le_succ n) x ∈ offStageDomain hT (n+1) (n+1)))
  check ``matchedCharts_cover `ActualOffLimitStageCharts (← `(
    ∀ {T : LevelTree} {n m : ℕ} (hT : NoTerminalVertices T) (h : n ≤ m)
      (x : Stage T n), x ∈ offStageDomain hT n n →
      ∃ c : MatchedCharts hT h, x ∈ c.old.source))
  check ``offLimitPoint_openEmbedding `ActualOffLimitChartTransport (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (n : ℕ),
      IsOpenEmbedding (offLimitPoint hT n)))
  check ``offLimitFiniteChart_source `ActualOffLimitChartTransport (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (n : ℕ) (c : (definingData T hT).FiniteChart n),
      (offLimitFiniteChart hT n c).source =
        {p | p ∈ c.val.target ∧ c.val.symm p ∈ offStageDomain hT n n}))
  check ``offLimitFiniteChart_value `ActualOffLimitChartTransport (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (n : ℕ) (c : (definingData T hT).FiniteChart n)
      (p : H4), p ∈ (offLimitFiniteChart hT n c).source →
        (offLimitFiniteChart hT n c p).val = (definingData T hT).finitePoint n (c.val.symm p)))
  check ``offLimitCharts_atlas `ActualOffLimitStageCompat (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T),
      (offLimitCharts hT).atlas = ⋃ n, range (fun e => (offLimitFiniteChart hT n e).symm)))
  check ``offLimitManifold `ActualOffLimitStageCompat (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T),
      letI := offLimitCharts hT
      IsManifold (𝓡∂ 4) ∞ (offLimit hT)))
  check ``oldChartIntoQuotient_eqOnSource `ActualOffLimitRegular (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (n : ℕ) (c : (definingData T hT).FiniteChart n),
      (finiteChartIntoQuotient hT n c) ≈
        ((offLimitChartIntoQuotient hT n c).restr (ActualStableStage.finiteChart hT n c).source)))
  check ``offLimit_subset_actualRegular `ActualOffLimitRegular (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T),
      offLimit hT ⊆ actualRegularLocus (definingData T hT)))
  check ``newClosedSeam_covered_by_successor `ActualOffLimitRegular (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (n : ℕ) (w : Vertex T (n+1)),
      (definingData T hT).finitePoint (n+1) '' closedSeam T (n+1) ⟨n,Nat.lt_succ_self _,w⟩ ⊆
        ⋃ c : (definingData T hT).FiniteChart (n+1), (offLimitChartIntoQuotient hT (n+1) c).target))
  check ``retainedIntoOffLimit_smoothEmbedding `ActualOffLimitRetainedSmooth (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T),
      letI := retainedCharts hT
      letI := offLimitCharts hT
      SmoothEmbedding4 (retainedIntoOffLimit hT)))

  let owned := #[`ActualOffLimitStageDomain, `ActualOffLimitStageCharts, `ActualOffLimitChartTransport,
    `ActualOffLimitStageCompat, `ActualOffLimitRegular, `ActualOffLimitRetainedSmooth]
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
      (`ActualExplicitDefining, ``definingData),
      (`ActualRetainedRegularInclusion, ``actualRegularLocus),
      (`ActualRetainedRegularInclusion, ``finiteChartIntoQuotient),
      (`ActualRetainedStableCover, ``isOpen_quotient_outsideLevel),
      (`ActualRetainedStableCover, ``quotient_singleton_off_limit),
      (`ActualRetainedStableConsumer, ``actual_finitePoint_embedding),
      (`ActualStableChartTransport, ``ActualStableStage.finiteChart_value),
      (`ActualStableStageCompat, ``retainedCharts),
      (`ActualSeamChartOverlap, ``ActualExplicitSeam.stageMap_mem_rounded_source_iff),
      (`ActualSeamChartOverlap, ``ActualExplicitSeam.rounded_apply_lift),
      (`SSLeafCarrier, ``SSLeafCarrier.childMark_eq_parentMark),
      (`Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockCover,
        ``CassonDesignRealization.ArbitraryTree.InfiniteCorrected.block_not_mem_two_levels)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualOffLimitAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms offLimitManifold
#print axioms newClosedSeam_covered_by_successor
#print axioms retainedIntoOffLimit_smoothEmbedding

end Poincare4D.ActualOffLimitStage
