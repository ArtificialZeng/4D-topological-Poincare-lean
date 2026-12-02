import ActualFirstSuccessorSpineTerminal
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Poincare4D.ActualMitosis
open Lean Elab Command Set Topology unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteChildTraceHomotopy (componentConstants)
open FiniteKinkParentReplacement (projection inclusion)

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
  check ``firstEmbeddedNormalizedMap_parent `ActualFirstSuccessorComposite (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (p : FirstParentTree T v),
      firstEmbeddedNormalizedMap T v (firstSuccessorParentCell T v p) =
        lower (componentConstants (FirstSign T v)) (firstGraphMark T v)
          (projection (T.sign 6 v) (firstParentTreeMap T v p))))
  check ``firstEmbeddedNormalizedMap_graph `ActualFirstSuccessorComposite (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (z : FirstGraphFamily T v),
      firstEmbeddedNormalizedMap T v (firstSuccessorGraphCell T v z) =
        cell (componentConstants (FirstSign T v)) (firstGraphMark T v)
          (mappingCylinderOriginal (componentConstants (FirstSign T v))
            ⟨z.1,inclusion (FirstSign T v z.1) z.2⟩)))
  check ``firstEmbeddedNormalizedMap_collar_one `ActualFirstSuccessorComposite (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1),
      firstEmbeddedNormalizedMap T v (firstSuccessorCollarCell T v w 1) =
        lower (componentConstants (FirstSign T v)) (firstGraphMark T v)
          (projection (T.sign 6 v) (firstParentMark T v ⟨w,axisMark (FirstCount T v w)⟩))))
  check ``firstProjectedParentTree_null `ActualFirstSuccessorFilling (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), (firstProjectedParentTree T v).Nullhomotopic))
  check ``firstConnectingTree_contractible `ActualFirstSuccessorTreeCollapse (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), ContractibleSpace (FirstConnectingTree T v)))
  check ``firstFilledParent_contractible `ActualFirstSuccessorFilledCore (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), ContractibleSpace (FirstFilledParent T v)))
  check ``firstGraphRegroupHomeomorph `ActualFirstSuccessorAdjunction (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), FirstSuccessorComplex T v ≃ₜ FirstGraphAdjunction T v))
  check ``firstFilledGraphEquiv `ActualFirstSuccessorAdjunction (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), ContinuousMap.HomotopyEquiv (FirstFilledAdjunction T v) (FirstFilledGraphAdjunction T v)))
  check ``firstEmbeddedNormalizedMap_collar_tracks `ActualFirstSuccessorTracks (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1) (t : I),
      firstEmbeddedNormalizedMap T v (firstSuccessorCollarCell T v w t) ∈
        range (firstFilledParentMap T v) ∪ range (firstChildAxisTrack T v w)))
  check ``firstMarkedGraphComparison_child `ActualFirstSuccessorSpineReduction (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (z : FirstGraphFamily T v),
      firstMarkedGraphComparison T v (firstGraphAdjunctionGraph T v z) = firstFilledGraphChild T v z))
  check ``firstSuccessorSpineEquivalence_iff `ActualFirstSuccessorSpineReduction (← `(
    ∀ (T : LevelTree) (v : Vertex T 6),
      (∃ e : ContinuousMap.HomotopyEquiv (FirstSuccessorComplex T v) (Branch T v 1), e.toFun = firstSuccessorComplexMap T v) ↔
      (∃ e : ContinuousMap.HomotopyEquiv (FirstGraphAdjunction T v) (FirstFilledGraphAdjunction T v),
        e.toFun = firstMarkedGraphComparison T v)))
  check ``firstSuccessorSpineEquivalence_of_wedge `ActualFirstSuccessorSpineReduction (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), FirstSuccessorWedgeLeaf T v →
      ∃ e : ContinuousMap.HomotopyEquiv (FirstSuccessorComplex T v) (Branch T v 1), e.toFun = firstSuccessorComplexMap T v))

  check ``firstAxisTipHEP `ActualFirstSuccessorPointHEP (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), GraphTipHEP (innerGraphTip T v)))
  check ``firstCenterTipHEP `ActualFirstSuccessorPointHEP (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), GraphTipHEP (firstCenterGraphTip T v)))
  check ``firstWedgeAxisMotion_read `ActualFirstSuccessorSpineTerminal (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1) (u : I),
      wedgeGraph (firstCenterGraphTip T v) (firstWedgeAxisMotion T v (u,w)) =
        firstWedgeCollar T v w u))
  check ``firstSuccessorSpineEquivalence `ActualFirstSuccessorSpineTerminal (← `(
    ∀ (T : LevelTree) (v : Vertex T 6),
      ∃ e : ContinuousMap.HomotopyEquiv (FirstSuccessorComplex T v) (Branch T v 1), e.toFun = firstSuccessorComplexMap T v))

  let owned := #[`ActualFirstSuccessorComposite, `ActualFirstSuccessorFilling,
    `ActualFirstSuccessorTreeCollapse, `ActualFirstSuccessorDiskCone,
    `ActualFirstSuccessorCircleTrace, `ActualFirstSuccessorFilledCore,
    `ActualFirstSuccessorAdjunction, `ActualFirstSuccessorTracks, `ActualFirstSuccessorSpineReduction,
    `ActualFirstSuccessorHEP, `ActualFirstSuccessorPointHEP, `ActualFirstSuccessorStar,
    `ActualFirstSuccessorWedgeMove, `ActualFirstSuccessorSpineTerminal]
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
      (`ActualUpperParentTree, ``firstParentTreeMap_leaf),
      (`ActualUpperFirstPhysical, ``firstCollarArc),
      (`ActualUpperFirstModel, ``firstNormalizedEquiv),
      (`ActualUpperFirstModel, ``firstNormalizedEquiv_child),
      (`ActualUpperFirstMark, ``firstParentMotion),
      (`Poincare4D.TraceSpanReduction, ``TraceSpanReduction.spanEquiv),
      (`Poincare4D.FinitePinchedNullity, ``FinitePinchedNullity.nullhomotopic_of_circle_nullhomotopic),
      (`Poincare4D.FiniteLoopMotion, ``FinitePinchedNullity.loopParameter),
      (`Poincare4D.ParametricAdjunction, ``ParametricAdjunction.desc),
      (`Poincare4D.HomotopicChildAttachment, ``HomotopicChildAttachment.traceSpanEquiv)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualFirstSuccessorSpineAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms firstFilledParent_contractible
#print axioms firstMarkedGraphComparison_child
#print axioms firstSuccessorSpineEquivalence_iff
#print axioms firstSuccessorSpineEquivalence

end Poincare4D.ActualMitosis
