import B7ChildCoreRay
import B7ChildZeroMeridian
import Lean

/-! Exact interface types for the original child-core inclusion. -/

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

