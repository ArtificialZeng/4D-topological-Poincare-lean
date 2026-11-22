import ActualUpperFirstModel
import ActualUpperFirstChildComplex
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Poincare4D.ActualMitosis
open Lean Elab Command Set Topology unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open DifferentialGeometry.Topology.Homotopy (StrongDeformationRetract)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkCoreGraph (PinchedInterval)
open FiniteKinkParentReplacement (inclusion projection)
open FiniteChildrenCollarAbsorption (outerMap productCollar)
open FiniteChildTraceHomotopy (componentConstants)
open CoreFramedTubeBridge (explicitAttachMap)
open GlobalSelfPlumbing (Plane normalRadius)
open PlacementContractR3 (Spines)
open Thm51Rows34 (InternalTower)
open AdjunctionGroupGeneration (KillsPi1)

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
  check ``nativeBlockGraphRetract `ActualUpperNativeGraph (← `(
    ∀ {n : ℕ} (sign : Fin n → Bool), StrongDeformationRetract (nativeBlockGraph sign)))
  check ``rootGraph_eq_range `ActualUpperNativeGraph (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), rootGraph T v = range (rootGraphMap T v)))
  check ``rootGraphRetract `ActualUpperNativeGraph (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), StrongDeformationRetract (rootGraph T v)))
  check ``isClosedEmbedding_branchLayerGraphs `ActualUpperNativeGraph (← `(
    ∀ {T : LevelTree} {v : Vertex T 6} {j k : ℕ} (h : j ≤ k),
      IsClosedEmbedding (branchLayerGraphs (T := T) (v := v) h)))
  check ``firstPort_surjective `ActualUpperFirstMark (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), Function.Surjective (firstPort T v)))
  check ``firstParentMark_apply `ActualUpperFirstMark (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1)
      (a : FiniteKinkPorts.OuterTorus (FirstCount T v w)),
      firstParentMark T v ⟨w,a⟩ =
        explicitAttachMap (T.sign 6 v) (fun _ => FirstCount T v w) (firstPort T v w)
          ((FiniteCorrectedOuterMark.markingTwist (T.sign 7 w.val)).symm a)))
  check ``firstGraphMark_interval `ActualUpperFirstMark (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1) (t : I)
      (b : Metric.closedBall (0 : Plane) normalRadius),
      firstGraphMark T v ⟨w,((FiniteOuterCoordinates.circleCoordinate (FirstCount T v w)).symm
        ((t : ℝ) : loopCircle),b)⟩ =
        FiniteKinkFundamentalGroup.quotientMap (T.kinkCount 6 v)
          (FiniteKinkFundamentalGroup.parameterPoint (T.kinkCount 6 v) (firstPort T v w) t)))
  check ``firstParentMotion `ActualUpperFirstMark (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), (firstParentMark T v).Homotopy
      ((inclusion (T.sign 6 v)).comp (firstGraphMark T v))))
  check ``firstSpanHomeomorph `ActualUpperFirstPhysical (← `(
    ∀ (T : LevelTree) (v : Vertex T 6),
      Span (outerMap (FirstSign T v)) (firstParentMark T v) ≃ₜ Branch T v 1))
  check ``firstClosedCollars_read `ActualUpperFirstPhysical (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), firstClosedCollars T v = range
      (fun p : FirstTrace T v × I =>
        branchBlock T v (le_refl 1)
          (productCollar (FirstSign T v) (p.1,FiniteChildCollarAbsorption.inwardTime p.2)).1
          (productCollar (FirstSign T v) (p.1,FiniteChildCollarAbsorption.inwardTime p.2)).2)))
  check ``firstMarkReturn_fixed_off_collars `ActualUpperFirstPhysical (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (t : I) (x : Branch T v 1),
      x ∉ firstClosedCollars T v → firstMarkReturn T v (t,x) = x))
  check ``firstCollarArc_zero `ActualUpperFirstPhysical (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1),
      firstCollarArc T v w 0 = firstInnerChild T v
        ⟨w,inclusion (FirstSign T v w) (axisGraphEndpoint (FirstSign T v w))⟩))
  check ``firstCollarArc_one `ActualUpperFirstPhysical (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1),
      firstCollarArc T v w 1 = branchStep T v 0
        (branchRootHomeomorph T v (firstParentMark T v ⟨w,axisMark (FirstCount T v w)⟩))))
  check ``isClosedEmbedding_firstChildComplexMap `ActualUpperFirstChildComplex (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), IsClosedEmbedding (firstChildComplexMap T v)))
  check ``firstChildComplexMap_arc `ActualUpperFirstChildComplex (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1) (t : I),
      firstChildComplexMap T v (adjunctionCell (collarArcFoot T v) (innerGraphTip T v) (w,t)) =
        firstCollarArc T v w t))
  check ``firstNormalizedEquiv `ActualUpperFirstModel (← `(
    ∀ (T : LevelTree) (v : Vertex T 6),
      ContinuousMap.HomotopyEquiv (Branch T v 1) (Span (componentConstants (FirstSign T v)) (firstGraphMark T v))))
  check ``firstNormalizedEquiv_parent `ActualUpperFirstModel (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (p : FiniteKinkPlumbing.Space (T.sign 6 v)),
      firstNormalizedEquiv T v (branchStep T v 0 (branchRootHomeomorph T v p)) =
        lower (componentConstants (FirstSign T v)) (firstGraphMark T v) (projection (T.sign 6 v) p)))
  check ``firstNormalizedEquiv_child `ActualUpperFirstModel (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (b : FirstChildren T v),
      firstNormalizedEquiv T v (firstInnerChild T v b) =
        cell (componentConstants (FirstSign T v)) (firstGraphMark T v)
          (mappingCylinderOriginal (componentConstants (FirstSign T v)) b)))
  check ``placedLayerGraphs_killsPi1 `ActualUpperFirstModel (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) {Q : LevelTree} (J : InternalTower Q 5 T 12)
      (S : Spines Q 5) (D : Spines T 12) (hA : J.Agreement S D 3 (by decide) (by decide))
      {j : ℕ} (h : j ≤ 5),
      KillsPi1 ((placedUpperSixInclusion J S D hA v).comp (placedLayerGraphs T v J h))))

  let owned := #[`ActualUpperNativeGraph, `ActualUpperFirstMark, `ActualUpperFirstPhysical,
    `ActualUpperFirstChildComplex, `ActualUpperFirstModel]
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
      (`ActualUpperBranch, ``Branch),
      (`ActualUpperBranch, ``branchRootHomeomorph),
      (`ActualUpperBranch, ``branchReparamAttach),
      (`ActualUpperBranchAdjunction, ``branchSuccessorHomeomorph),
      (`ActualRelativeUpperSixNullity, ``placedBranchHomeomorph),
      (`ActualRelativeUpperSixNullity, ``placedUpperSix_killsPi1),
      (`Poincare4D.FiniteKinkCoreGraph, ``FiniteKinkCoreGraph.strongDeformationRetractGraph),
      (`Poincare4D.FiniteKinkCoreRange, ``FiniteKinkRetraction.strongDeformationRetractActualCore),
      (`Poincare4D.FiniteKinkIntervalQuotient, ``FiniteKinkCoreGraph.intervalQuotientHomeomorph),
      (`Poincare4D.FiniteParentTraceHomotopy, ``FiniteParentTraceHomotopy.centerHomotopy),
      (`Poincare4D.FiniteParentTraceHomotopy, ``FiniteParentTraceHomotopy.inclusion_pinchedCircle),
      (`Poincare4D.FiniteKinkParentReplacement, ``FiniteKinkParentReplacement.spanEquiv),
      (`Poincare4D.FiniteChildrenCylinderComparison, ``FiniteChildrenCylinderComparison.comparison),
      (`Poincare4D.FiniteChildrenCollarAbsorption, ``FiniteChildrenCollarAbsorption.absorption_product),
      (`Poincare4D.HomotopicParentAttachment, ``HomotopicParentAttachment.returnHomotopy),
      (`Poincare4D.HomotopicChildAttachment, ``HomotopicChildAttachment.traceSpanEquiv),
      (`Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment, ``explicitAttachMap)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  for n in #[`Poincare4D.FiniteKinkCoreTower.strongDeformationRetractTerminal] do
    if seen.contains n then throwError "Unexpected proof from the earlier unary tower {n}"
  logInfo m!"ActualUpperGraphAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms rootGraphRetract
#print axioms isClosedEmbedding_firstChildComplexMap
#print axioms firstMarkReturn_fixed_off_collars
#print axioms firstNormalizedEquiv

end Poincare4D.ActualMitosis
