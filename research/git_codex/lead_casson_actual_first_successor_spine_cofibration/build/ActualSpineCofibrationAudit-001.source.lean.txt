import ActualSpineSeamRetraction
import ActualSpineParentIsolation
import ActualSpineChildIsolation
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Poincare4D.ActualMitosis
open Lean Elab Command Set Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open DifferentialGeometry.Topology.Homotopy (StrongDeformationRetract)
open GlobalSelfPlumbing (Ambient normalRadius)
open GlobalPlumbingInteriorCharts (localSource)
open PlacementContractR3 (physicalBoundary RootTorus rootMark)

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
  check ``isClosedEmbedding_firstSuccessorComplexMap `ActualUpperParentTree (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), IsClosedEmbedding (firstSuccessorComplexMap T v)))
  check ``firstSuccessorSpineEquivalence `ActualFirstSuccessorSpineTerminal (← `(
    ∀ (T : LevelTree) (v : Vertex T 6),
      ∃ e : ContinuousMap.HomotopyEquiv (FirstSuccessorComplex T v) (Branch T v 1), e.toFun = firstSuccessorComplexMap T v))
  check ``firstSuccessorComplexMap_avoids_rootMark `ActualUpperParentTree (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (p : FirstSuccessorComplex T v) (a : RootTorus T),
      (firstSuccessorComplexMap T v p).val ≠ rootMark T 7 a))
  check ``FirstSuccessorSpineHEP `ActualSpineCofibrationReduction (← `(
    ∀ T : LevelTree, Vertex T 6 → Prop))
  check ``firstSuccessorSpine_strongDeformationRetract_of_HEP `ActualSpineCofibrationReduction (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), FirstSuccessorSpineHEP T v →
      Nonempty (StrongDeformationRetract (range (firstSuccessorComplexMap T v)))))
  check ``firstSpineCrossing_isOpenEmbedding `ActualSpineSeamChart (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1),
      IsOpenEmbedding (firstSpineCrossing T v w)))
  check ``firstSeam_exact_line_neighborhood `ActualSpineSeamStraighten (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1),
      ∃ r : ℝ, 0 < r ∧
        ∃ hB : Metric.ball (0:Ambient) r ⊆ firstStraightCrossingSource T v w,
          ∃ F : ContinuousMap (Metric.ball (0:Ambient) r) (Branch T v 1),
            IsOpenEmbedding F ∧
            (∀ q, F q = firstStraightCrossing T v w ⟨q.val,hB q.property⟩) ∧
            (∀ q, q.val = 0 → F q = firstSuccessorComplexMap T v (firstSeamGraphPoint T v w)) ∧
            (∀ q, F q ∈ range (firstSuccessorComplexMap T v) ↔ q.val ∈ seamAxis) ∧
            (∀ q, (F q).val ∉ physicalBoundary T 7)))
  check ``firstSeam_actual_neighborhood_SDR `ActualSpineSeamRetraction (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1),
      ∃ U : Set (Branch T v 1), IsOpen U ∧
        firstSuccessorComplexMap T v (firstSeamGraphPoint T v w) ∈ U ∧
        (∀ x : U, x.val.val ∉ physicalBoundary T 7) ∧
        Nonempty (StrongDeformationRetract {x : U | x.val ∈ range (firstSuccessorComplexMap T v)})))
  check ``firstParentFoot_exact_neighborhood `ActualSpineParentIsolation (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1),
      ∃ U : Set (Branch T v 1), IsOpen U ∧
        firstPhysicalBackbone T v (firstBranchFoot T v w) ∈ U ∧
        U ⊆ range (firstParentOutsideChart T v) ∧
        (∀ y : U, y.val.val ∉ physicalBoundary T 7) ∧
        U ∩ range (firstSuccessorComplexMap T v) =
          U ∩ (range (firstPhysicalBackbone T v) ∪ range (firstPhysicalLeg T v w))))
  check ``firstChildPinchChart_openEmbedding `ActualSpineChildChart (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1) (k : Fin (FirstCount T v w)),
      IsOpenEmbedding (firstChildPinchChart T v w k)))
  check ``firstChildPinchCoord_real `ActualSpineChildChart (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1) (k : Fin (FirstCount T v w))
      (b : Bool) (u : ℝ),
      firstChildPinchCoord T v w k b u = if b then (0,(u:ℂ)) else ((u:ℂ),0)))

  check ``firstChildPinch_exact_cross_neighborhood `ActualSpineChildIsolation (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1) (k : Fin (FirstCount T v w)),
      ∃ r : ℝ, 0 < r ∧
        ∃ hB : Metric.ball (0:Ambient) r ⊆ localSource,
          ∃ F : ContinuousMap (Metric.ball (0:Ambient) r) (Branch T v 1),
            IsOpenEmbedding F ∧
            (∀ q, F q = firstChildPinchChart T v w k ⟨q.val,hB q.property⟩) ∧
            (∀ q, F q ∈ range (firstSuccessorComplexMap T v) ↔
              ∃ (b : Bool) (u : ℝ), q.val = firstChildPinchCoord T v w k b u)))
  check ``firstBranch_avoids_rootMark `ActualSpineChildIsolation (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (z : Branch T v 1) (a : RootTorus T),
      z.val ≠ rootMark T 7 a))

  let owned := #[`ActualSpineCofibrationReduction, `ActualSpineSeamChart, `ActualSpineSeamIsolation,
    `ActualSpineSeamStraighten, `ActualSpineSeamRetraction, `ActualSpineParentChart,
    `ActualSpineParentIsolation, `ActualSpineChildChart, `ActualSpineChildIsolation]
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
      (`ActualUpperParentTree, ``firstSuccessorComplexMap),
      (`ActualUpperParentTree, ``isClosedEmbedding_firstSuccessorComplexMap),
      (`ActualFirstSuccessorSpineTerminal, ``firstSuccessorSpineEquivalence),
      (`ActualUpperFirstPhysical, ``firstSpanHomeomorph_cell),
      (`ActualUpperParentEntry, ``firstEntryStage_read),
      (`ActualUpperParentConnector, ``firstParentConnectorLeg_eq_backbone_iff),
      (`Poincare4D.JointRetracing, ``JointRetracing.cancellation),
      (`Poincare4D.FiniteChildrenCollarAbsorption, ``FiniteChildrenCollarAbsorption.absorption_product),
      (`Poincare4D.AdjunctionOffTrace, ``AdjunctionOffTrace.isOpenEmbedding_cellAwayMap),
      (`Poincare4D.FiniteNormalCharts, ``FiniteNormalGerms.isOpenEmbedding_localChart),
      (`Poincare4D.FiniteKinkHomotopyType, ``FiniteKinkHomotopyType.inverse_quotient_mk)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualSpineCofibrationAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms firstSuccessorSpine_strongDeformationRetract_of_HEP
#print axioms firstSeam_actual_neighborhood_SDR
#print axioms firstParentFoot_exact_neighborhood
#print axioms firstChildGraph_pinch_read
#print axioms firstChildPinch_exact_cross_neighborhood
#print axioms firstBranch_avoids_rootMark

end Poincare4D.ActualMitosis
