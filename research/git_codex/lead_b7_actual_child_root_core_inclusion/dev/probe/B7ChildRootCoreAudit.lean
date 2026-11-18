import B7ChildCoreRay
import B7ChildZeroMeridian
import Lean

/-! Exact types and source origins for the original child-core inclusion. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

open Lean Elab Command
open Set Topology
open scoped ContinuousMap
open Poincare4D Poincare4D.B7ChildRootCore
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Poincare4D.PlacementContractR3 (GeometricTower Stage lowerSpine rootMark)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.Row4Design (theorem41Strong theorem42Branches branchSet)
open Poincare4D.B7RestrictedPort (oldChildCoreComplement childExteriorAnchor compareRight)
open Poincare4D.B7RestrictedRoof (annularAnchor)
open Poincare4D.B7WholeExterior (childExterior)
open Poincare4D.ActualReembeddingContract (PositiveBoundary)
open Poincare4D.ActualPlumbingMappingCylinder (PositiveTime)
open Poincare4D.FramingInvariant (PuncturedDisk)
open Poincare4D.GlobalSelfPlumbing (normalRadius)

run_cmd do
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × TSyntax `term) := #[
    (``deleted_core_eq, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 0),
        B7A.into Q a 2 '' lowerSpine (theorem42Branches G pin a).tower.spines 0 =
          range ((originalChildBlock Q a).comp (FiniteKinkCore.coreDisk (ChildSign Q a))))),
    (``oldCoreCoordinates, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 0),
        ↥((sourceRootCore Q a)ᶜ) ≃ₜ ↥(oldChildCoreComplement G pin a))),
    (``originalChildBlock_mem_complement_iff, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 0)
        (p : FiniteKinkPlumbing.Space (ChildSign Q a)),
        originalChildBlock Q a p ∈ oldChildCoreComplement G pin a ↔
          p ∉ range (FiniteKinkCore.coreDisk (ChildSign Q a)))),
    (``originalBlockRayChart, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 0),
        PositiveBoundary (ChildSign Q a) × PositiveTime ≃ₜ ↥(originalBlockExterior G pin a))),
    (``higherChildBlocks_off_core, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0),
        higherChildBlocks Q a ⊆ (sourceRootCore Q a)ᶜ)),
    (``source_core_complement_union, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0),
        (sourceRootCore Q a)ᶜ =
          (range (sourceRootBlock Q a) \ sourceRootCore Q a) ∪ higherChildBlocks Q a)),
    (``annularAnchor_originalMark, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 0)
        (h41 : theorem41Strong),
        (annularAnchor h41 G pin a).val =
          B7A.into Q a 2 (rootMark (B7A.tree Q a) 2 (markParameter Q a markedNormal.val)))),
    (``markedMeridian_killed, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 0),
        FundamentalGroup.map
          (ContinuousMap.inclusion (sdiff_subset : oldChildCoreComplement G pin a ⊆ branchSet Q 2 a))
          (markedBase G pin a) (markedMeridianClass G pin a) = 1)),
    (``oldCoreNormalRead_mark, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 0)
        (h : ChildCount Q a = 0) (w : PuncturedDisk normalRadius),
        oldCoreNormalRead_of_zero G pin a h (normalMarkInComplement G pin a w) = w)),
    (``markedKernel_at_actual_anchor_of_zero, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 0)
        (h41 : theorem41Strong), ChildCount Q a = 0 →
        ∀ h : childExterior h41 G pin a ⊆ oldChildCoreComplement G pin a,
          ∃ g : FundamentalGroup ↥(oldChildCoreComplement G pin a)
            (Set.inclusion h (childExteriorAnchor h41 G pin a)),
          g ≠ 1 ∧ FundamentalGroup.map
            (ContinuousMap.inclusion (sdiff_subset : oldChildCoreComplement G pin a ⊆ branchSet Q 2 a))
            (Set.inclusion h (childExteriorAnchor h41 G pin a)) g = 1)),
    (``compareRight_not_bijective_of_zero, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 0)
        (h41 : theorem41Strong) (F : Set (PortIndex Q 0)), ChildCount Q a = 0 →
        ¬ Function.Bijective (compareRight h41 G pin F a)))]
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

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let mut roots : Array Name := #[]
  for moduleName in #[`B7ChildRootCoreGeometry, `B7ChildCoreRay,
      `B7ChildMarkedMeridian, `B7ChildZeroMeridian] do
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
      (``B7RestrictedPort.oldChildCoreComplement, `B7RestrictedRightComparison),
      (``B7A.lowerSpine_model, `B7ASpines),
      (``B7A.into_block, `B7AMap),
      (``Row4Design.theorem42Branches, `B7TopologicalSubTower),
      (``ActualLowSpinePi1Proof.rayHomeo, `LowSpineCollar),
      (``ActualLowSpinePi1Proof.root_overlap_mem_positiveBoundary, `LowSpineCollar),
      (``B7RestrictedRoof.annularAnchor, `B7RestrictedRoofPhase),
      (``Reembedding44.ZeroKinkCoreComplement.wholeCoordinates, `ZeroKinkCoreComplement),
      (``Thm51Rows34.whole_outside, `R34Instances),
      (``FramingInvariant.normalWinding_rotation, `Poincare4D.PuncturedNormalWinding)] do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless seen.contains name && (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing exact supplier {name} from {moduleName} in owned closure"
    logInfo m!"SUPPLIER_PASS {name} {moduleName}"
  unless allowed.all axioms.contains do
    throwError "Unexpected closure axiom set {axioms.toList}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={seen.size} axioms={axioms.toList}"
