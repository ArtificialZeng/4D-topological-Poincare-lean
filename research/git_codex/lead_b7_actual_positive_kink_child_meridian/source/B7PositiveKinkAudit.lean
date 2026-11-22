import B7NormalizeChildWinding
import Lean

/-! Ownership, dependency safety, and source origins for original outgoing winding and the marked child meridian. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

open Lean Elab Command
open Set Topology
open scoped ContinuousMap
open Poincare4D Poincare4D.B7ChildRootCore Poincare4D.B7ChildOutgoing
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex)
open Poincare4D.PlacementContractR3 (GeometricTower Stage lowerSpine rootMark)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.Row4Design (theorem41Strong theorem42Branches branchSet)
open Poincare4D.B7RestrictedPort (oldChildCoreComplement childExteriorAnchor compareRight)
open Poincare4D.B7RestrictedRoof (annularAnchor)
open Poincare4D.B7WholeExterior (childExterior)
open Poincare4D.ActualReembeddingContract (PositiveBoundary)
open Poincare4D.ActualPlumbingMappingCylinder (PositiveTime)
open Poincare4D.FramingInvariant (PuncturedDisk)
open DifferentialGeometry.Topology (loopCircle)

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let mut roots : Array Name := #[]
  for moduleName in #[`B7ChildOutgoingGeometry, `B7PeripheralWinding, `B7OutgoingWindingExtension,
      `B7MarkedWindingCriterion, `B7KinkPhaseCorrection, `B7WindingAlgebra, `B7NormalizeChildWinding] do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
    let some data := env.header.moduleData[idx.toNat]? |
      throwError "Missing module data {moduleName}"
    for name in data.constNames do
      unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected owned origin {name}"
      roots := roots.push name
    logInfo m!"OWNED_MODULE {moduleName} {data.constNames.size}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in roots do
    let some info := env.find? name | throwError "Missing owned constant {name}"
    if info.isAxiom || info.isUnsafe || info.isPartial ||
        (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Unaccepted owned constant {name}"
    logInfo m!"OWNED_PASS {name} private={isPrivateName name}"

  -- Every owned constant is a root of this traversal, so the axiom and
  -- safety checks apply to each owned constant as well as their union.
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut pending := roots
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let some info := env.find? name | throwError "Missing closure constant {name}"
      if info.isUnsafe || info.isPartial then
        throwError "Unsafe or partial closure constant {name}"
      if info.isAxiom then
        unless allowed.contains name do
          throwError "Nonstandard closure axiom {name}"
        axioms := axioms.insert name
      let values := match info with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match info with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for dependency in structural do
        unless seen.contains dependency do
          pending := pending.push dependency
      for expression in values.push info.type do
        for dependency in expression.getUsedConstants do
          unless seen.contains dependency do
            pending := pending.push dependency
  for (name, moduleName) in #[
      (``B7RestrictedPort.compareRight_core_condition, `B7RestrictedRightComparison),
      (``B7ChildRootCore.markedBase_is_anchor, `B7ChildMarkedMeridian),
      (``B7ChildRootCore.markedMeridian_killed, `B7ChildMarkedMeridian),
      (``B7ChildRootCore.oldCoreCoordinates, `B7ChildRootCoreGeometry),
      (``B7ChildRootCore.source_core_complement_union, `B7ChildCoreRay),
      (``B7A.into_block, `B7AMap),
      (``B7BBranch.branchSet_pairwise_disjoint, `B7AdjustedChildFamily),
      (``FiniteKinkTubeGenerators.centerCircle_homotopic_canonicalCircle,
        `Poincare4D.FiniteTubeGeneratorHomotopy),
      (``B7RoofCover.continuous_of_finite_closed_cover, `B7RoofCoverPasting)] do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless seen.contains name && (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing exact supplier {name} from {moduleName} in owned closure"
    logInfo m!"SUPPLIER_PASS {name} {moduleName}"
  unless allowed.all axioms.contains do
    throwError "Unexpected closure axiom set {axioms.toList}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={seen.size} axioms={axioms.toList}"

run_cmd do
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × TSyntax `term) := #[
    (``normalized_outgoing_zero, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0)
        (f : C(↥(rootExterior (B7A.tree Q a)),loopCircle)) (w : Vertex (B7A.tree Q a) 1),
        outgoingLongitudeWinding a (normalizedCandidate a f) w = 0)),
    (``normalized_incoming_winding, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0)
        (f : C(↥(rootExterior (B7A.tree Q a)),loopCircle)),
        winding ((normalizedCandidate a f).comp (markedCircleAtRoot a)) =
          winding (f.comp (markedCircleAtRoot a)))),
    (``markedMeridian_detected_by_root_winding, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0) (G : GeometricTower Q 3) (pin : BlockPin G)
        (f : C(↥(rootExterior (B7A.tree Q a)),loopCircle)),
        winding (f.comp (markedCircleAtRoot a)) ≠ 0 → markedMeridianClass G pin a ≠ 1))]
  let binderInfos := fun (type : Expr) => Id.run do
    let mut type := type
    let mut infos : Array BinderInfo := #[]
    while let .forallE _ _ body info := type.consumeMData do
      infos := infos.push info
      type := body
    return infos
  for (name, syntaxType) in contracts do
    let some info := env.find? name | throwError "Missing declaration {name}"
    let expected ← liftTermElabM do
      let type ← Term.elabType syntaxType
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    unless info.levelParams.isEmpty && !expected.hasMVar && binderInfos info.type == binderInfos expected &&
        (← liftTermElabM <| Meta.isDefEq info.type expected) do
      throwError "Exact type mismatch for {name}:\nactual: {info.type}\nexpected: {expected}"
    logInfo m!"EXACT_TYPE_PASS {name}"

