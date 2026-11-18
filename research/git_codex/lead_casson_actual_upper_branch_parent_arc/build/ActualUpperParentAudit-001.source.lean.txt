import ActualUpperParentTree
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Poincare4D.ActualMitosis
open Lean Elab Command Set Topology unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open GlobalSelfPlumbing (Ambient)
open PlacementContractR3 (Stage blockIn rootMark RootTorus)
open SmoothStageLead
open InteriorHalfSpace (modelChart)
open GlobalPlumbingInteriorAtlas (ambientEquiv)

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
  check ``firstEntryStage_chart `ActualUpperParentEntry (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1) (t : I),
      firstEntryChart T v w (firstEntryStage T v w t) =
        modelChart (ambientEquiv (firstEntryCoord T v w t))))
  check ``firstEntryCoord_transverse `ActualUpperParentEntry (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1) (t : ℝ),
      HasDerivAt (fun u => (firstEntryCoord T v w u).1.im)
        (-(ActualExplicitSeam.collar (firstSeam T v w)).ε / 2) t ∧
        -(ActualExplicitSeam.collar (firstSeam T v w)).ε / 2 < 0))
  check ``isClosedEmbedding_firstParentArcFamily `ActualUpperParentArcs (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), IsClosedEmbedding (firstParentArcFamily T v)))
  check ``firstParentArc_explicit_zero `ActualUpperParentArcs (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1),
      firstParentArc T v w 0 =
        CoreFramedTubeBridge.explicitAttachMap (T.sign 6 v) (fun _ => FirstCount T v w)
          (firstPort T v w) (axisMark (FirstCount T v w))))
  check ``firstParentArc_avoids_full_marks `ActualUpperParentPaste (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1) {t : I},
      t ≠ 0 → firstParentArc T v w t ∉ range (firstParentMark T v)))
  check ``firstParentArc_eq_child_iff `ActualUpperParentPaste (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1) (t : I)
      (x : FirstChildComplex T v),
      firstParentArcInBranch T v w t = firstChildComplexMap T v x ↔
        t = 0 ∧ x = firstChildComplexTip T v w))
  check ``isClosedEmbedding_firstExtendedChildComplexMap `ActualUpperParentPaste (← `(
    ∀ (T : LevelTree) (v : Vertex T 6),
      IsClosedEmbedding (firstExtendedChildComplexMap T v)))
  check ``firstParentArc_common_outside_chart `ActualUpperParentExit (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1) {t : I},
      t ≠ 0 → blockIn T 7 6 (by decide) v (firstParentArc T v w t) ∈
        (canonChart T 7 6 (by decide) v none).source))
  check ``firstBranchFoot_injective `ActualUpperParentConnector (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), Function.Injective (firstBranchFoot T v)))
  check ``isClosedEmbedding_firstParentTreeMap `ActualUpperParentTree (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), IsClosedEmbedding (firstParentTreeMap T v)))
  check ``firstParentTreeMap_leaf `ActualUpperParentTree (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1),
      firstParentTreeMap T v (firstParentTreeLeaf T v w) =
        firstParentMark T v ⟨w,axisMark (FirstCount T v w)⟩))
  check ``firstParentTreeMap_boundary_iff `ActualUpperParentTree (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (p : FirstParentTree T v),
      firstParentTreeMap T v p ∈ FiniteKinkBoundary.boundarySet (T.sign 6 v) ↔
        ∃ w, p = firstParentTreeLeaf T v w))
  check ``firstParentTreeMap_avoids_full_marks `ActualUpperParentTree (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (p : FirstParentTree T v),
      (∀ w, p ≠ firstParentTreeLeaf T v w) →
        firstParentTreeMap T v p ∉ range (firstParentMark T v)))
  check ``firstParentTree_eq_child_iff `ActualUpperParentTree (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (p : FirstParentTree T v) (x : FirstChildComplex T v),
      firstParentTreeInBranch T v p = firstChildComplexMap T v x ↔
        ∃ w, p = firstParentTreeLeaf T v w ∧ x = firstChildComplexTip T v w))
  check ``isClosedEmbedding_firstSuccessorComplexMap `ActualUpperParentTree (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), IsClosedEmbedding (firstSuccessorComplexMap T v)))
  check ``firstSuccessorComplexMap_avoids_rootMark `ActualUpperParentTree (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (p : FirstSuccessorComplex T v) (a : RootTorus T),
      (firstSuccessorComplexMap T v p).val ≠ rootMark T 7 a))

  let owned := #[`ActualUpperParentEntry, `ActualUpperParentArcs, `ActualUpperParentPaste,
    `ActualUpperParentExit, `ActualUpperParentOutsideCoords, `ActualUpperParentConnector,
    `ActualUpperParentTree]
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
      (`ActualUpperBranch, ``branchRootHomeomorph),
      (`ActualUpperFirstMark, ``firstParentMark_apply),
      (`ActualUpperFirstPhysical, ``firstCollarArc_one),
      (`ActualUpperFirstChildComplex, ``firstChildComplexMap),
      (`ActualUpperFirstChildComplex, ``isClosedEmbedding_firstChildComplexMap),
      (`ActualCorrectedStageAdjunction, ``ActualCorrectedFrontier.old_eq_child_iff),
      (`ActualExplicitSeamAtlas, ``ActualExplicitSeam.collar),
      (`SSLeafCrossing, ``SSLeafCrossing.crossingPatch),
      (`CanonCharts, ``canonChart),
      (`SBA5BaseR2, ``SBA5.BaseR2.offBlock_boundary),
      (`Poincare4D.FiniteNormalCharts, ``FiniteNormalGerms.outsideChart),
      (`Poincare4D.BoundaryPeriodicOutside, ``BoundaryPeriodicOutside.gamma_core_im),
      (`Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment,
        ``CoreFramedTubeBridge.explicitAttachMap)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualUpperParentAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms firstParentArcInBranch_zero
#print axioms firstParentTreeMap_avoids_full_marks
#print axioms isClosedEmbedding_firstSuccessorComplexMap
#print axioms firstSuccessorComplexMap_avoids_rootMark

end Poincare4D.ActualMitosis
