import ActualSBDefiningData
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualSBDefining
open Lean Elab Command Set
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (FullHandle Stage SBDefiningData RootTorus rootMark standardMark)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open CorrectedPresentation (definingRegion)
open GlobalSelfPlumbing (Ambient)
open CassonDesignRealization.ArbitraryTree (actualFiniteModel nodeEmbedding)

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
  check ``actualSBDefiningData `ActualSBDefiningData (← `(
    ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T → PlacementContractR3.SBDefiningData T))
  check ``actualSBDefiningDataTarget_holds `ActualSBDefiningData (← `(
    ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T),
      ∃ D : PlacementContractR3.SBDefiningData T, D.region = definingRegion T ∧
        (∀ n, HEq (D.finiteModel n) (actualFiniteModel T n)) ∧
        D.smoothStage = certifiedSmoothStage T))
  check ``actualSBDefiningData_region `ActualSBDefiningData (← `(
    ∀ (T : LevelTree) (hT : NoTerminalVertices T),
      (actualSBDefiningData T hT).region = definingRegion T))
  check ``actualSBDefiningData_finiteModel `ActualSBDefiningData (← `(
    ∀ (T : LevelTree) (hT : NoTerminalVertices T) (n : ℕ),
      (actualSBDefiningData T hT).finiteModel n = actualFiniteModel T n))
  check ``actualSBDefiningData_smoothStage `ActualSBDefiningData (← `(
    ∀ (T : LevelTree) (hT : NoTerminalVertices T),
      (actualSBDefiningData T hT).smoothStage = certifiedSmoothStage T))
  check ``sliceCoordinates_normal `ActualSBDefiningTransport (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T (n+1)) (x : FullHandle T),
      (sliceCoordinates T n v x).2 = x.2))
  check ``actualSBDefiningData_slice_val `ActualSBDefiningData (← `(
    ∀ (T : LevelTree) (hT : NoTerminalVertices T) (n : ℕ) (v : Vertex T (n+1))
      (x : FullHandle T),
      ((actualSBDefiningData T hT).slice n v x).val =
        nodeEmbedding T (n+1) v (sliceCoordinates T n v x)))
  check ``actualSBDefiningData_finite_root `ActualSBDefiningData (← `(
    ∀ (T : LevelTree) (hT : NoTerminalVertices T) (n : ℕ) (a : RootTorus T),
      ((actualSBDefiningData T hT).finiteModel n (rootMark T n a)).val =
        standardMark (rootKinks T) a))
  check ``actualSBDefiningData_exterior_atlas `ActualSBDefiningData (← `(
    ∀ (T : LevelTree) (hT : NoTerminalVertices T) (n : ℕ),
      ((actualSBDefiningData T hT).exteriorCharts n).atlas =
        (fun c : OpenPartialHomeomorph (Stage T n) (EuclideanHalfSpace 4) =>
          (actualFiniteModel T n).symm.toOpenPartialHomeomorph.trans c) ''
            (certifiedSmoothStage T n).charts.atlas))
  check ``actualExterior_forward `ActualSBDefiningTransport (← `(
    ∀ (T : LevelTree) (n : ℕ),
      letI := (certifiedSmoothStage T n).charts
      letI := actualExteriorCharts T n
      ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (actualFiniteModel T n)))
  check ``actualExterior_inverse `ActualSBDefiningTransport (← `(
    ∀ (T : LevelTree) (n : ℕ),
      letI := (certifiedSmoothStage T n).charts
      letI := actualExteriorCharts T n
      ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (actualFiniteModel T n).symm))
  check ``actualSBDefiningData_block_charts `ActualSBDefiningData (← `(
    ∀ (T : LevelTree) (hT : NoTerminalVertices T) (n d : ℕ) (hd : d ≤ n)
      (v : Vertex T d) (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))),
      letI := ((actualSBDefiningData T hT).smoothStage n).charts
      ∃ φ : PartialDiffeomorph 𝓘(ℝ,Ambient) (𝓡∂ 4) Ambient (Stage T n) ∞,
        φ.source = ThreeStageSmoothAtlas.blockSrc i ∧
        ∀ p hp, φ p = PlacementContractR3.blockIn T n d hd v
          (ThreeStageSmoothAtlas.blockMap (T.sign d v) i ⟨p,hp⟩).val))
  check ``actualSBDefiningData_transported_block_charts `ActualSBDefiningData (← `(
    ∀ (T : LevelTree) (hT : NoTerminalVertices T) (n d : ℕ) (hd : d ≤ n)
      (v : Vertex T d) (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))),
      letI : ChartedSpace (EuclideanHalfSpace 4) (Exterior T n) :=
        (actualSBDefiningData T hT).exteriorCharts n
      ∃ φ : PartialDiffeomorph 𝓘(ℝ,Ambient) (𝓡∂ 4) Ambient (Exterior T n) ∞,
        φ.source = ThreeStageSmoothAtlas.blockSrc i ∧
        ∀ p hp, φ p = (actualSBDefiningData T hT).finiteModel n
          (PlacementContractR3.blockIn T n d hd v
            (ThreeStageSmoothAtlas.blockMap (T.sign d v) i ⟨p,hp⟩).val)))

  let owned := #[`ActualSBDefiningTarget, `ActualSBDefiningTransport, `ActualSBDefiningData]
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
      (`CandidateTargets, ``CoreCassonTarget.NoTerminalVertices),
      (`PlacementGeometryR3, ``PlacementContractR3.SBDefiningData),
      (`PlacementSuppliersR3, ``PlacementContractR3.correctedCalibration),
      (`SpinesR3Instances, ``SpinesR3Assembly.finiteSpines),
      (`Nov18SmoothStageClosed, ``ParentCollarLead.smoothStageTarget_holds_nov18),
      (`ActualWholeChildFiniteModel, ``actualFiniteModel),
      (`ActualWholeChildFiniteModel, ``CassonDesignRealization.ArbitraryTree.actualFiniteModel_coherent),
      (`ActualWholeChildFiniteModel, ``CassonDesignRealization.ArbitraryTree.actualFiniteModel_root),
      (`ActualWholeChildNesting, ``CassonDesignRealization.ArbitraryTree.definingRegionsStrictNesting_holds),
      (`CorrectedPresentationTarget, ``definingRegion),
      (`Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions,
        ``CassonDesignRealization.ArbitraryTree.actualRegions),
      (`Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions, ``nodeEmbedding),
      (`Poincare4D.Freedman.Casson.TreeRealization.ArbitraryChildReplacement,
        ``CassonMarkedFamily.Arbitrary.baseRescale),
      (`DifferentialGeometry.Topology.Manifold.Homeomorph.Transport,
        ``DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace),
      (`DifferentialGeometry.Topology.Manifold.Homeomorph.Transport,
        ``DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback),
      (`DifferentialGeometry.Topology.Manifold.Homeomorph.Transport,
        ``DifferentialGeometry.Manifold.Homeomorph.contMDiff_pullback),
      (`DifferentialGeometry.Topology.Manifold.Homeomorph.Transport,
        ``DifferentialGeometry.Manifold.Homeomorph.contMDiff_symm_pullback)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualSBDefiningAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms actualSBDefiningData
#print axioms actualSBDefiningDataTarget_holds
#print axioms actualSBDefiningData_transported_block_charts

end Poincare4D.ActualSBDefining
