import B7MarkedWindingCriterion
import B7KinkPhaseCorrection
import B7WindingAlgebra
import Lean

/-! Exact interface types for original outgoing winding and the marked child meridian. -/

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
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × TSyntax `term) := #[
    (``exterior_cover, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0),
        (rootCore (B7A.tree Q a))ᶜ =
          rootExterior (B7A.tree Q a) ∪ ⋃ w : Vertex (B7A.tree Q a) 1,
            upperBranch (B7A.tree Q a) w)),
    (``exterior_root_branch_overlap, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0) (w : Vertex (B7A.tree Q a) 1),
        rootExterior (B7A.tree Q a) ∩ upperBranch (B7A.tree Q a) w =
          range (attach (B7A.tree Q a) w))),
    (``outgoingLongitude_fills, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0) (w : Vertex (B7A.tree Q a) 1),
        (torusOnBranch a w).comp (longitudeParam ((B7A.tree Q a).kinkCount 1 w)) =
          (outgoingCoreFilling a w).comp (outgoingDiskBoundary a w))),
    (``outgoingMeridianWinding_zero, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0)
        (f : C(↥(rootExterior (B7A.tree Q a)),loopCircle))
        (w : Vertex (B7A.tree Q a) 1),
        winding ((f.comp (torusOnRoot a w)).comp (meridianParam ((B7A.tree Q a).kinkCount 1 w))) = 0)),
    (``extends_on_branch_iff, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0)
        (f : C(↥(rootExterior (B7A.tree Q a)),loopCircle))
        (w : Vertex (B7A.tree Q a) 1),
        (∃ g : C(↥(upperBranch (B7A.tree Q a) w),loopCircle),
          g.comp (torusOnBranch a w) = f.comp (torusOnRoot a w)) ↔
          outgoingLongitudeWinding a f w = 0)),
    (``winding_candidate_extends_iff, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0)
        (f : C(↥(rootExterior (B7A.tree Q a)),loopCircle)),
        (∃ g : C(Exterior (B7A.tree Q a),loopCircle), g.comp (rootToExterior a) = f) ↔
          ∀ w : Vertex (B7A.tree Q a) 1, outgoingLongitudeWinding a f w = 0)),
    (``signedKinkPhase_center, ← `(
      ∀ {n : ℕ} (s : Fin n → Bool) (k j : Fin n),
        ((signedKinkPhase s k).comp (FiniteKinkGeneratorTubes.coreCircle s j)).Homotopic
          (diagonalPhase k j))),
    (``markedCircle_same, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0) (G : GeometricTower Q 3) (pin : BlockPin G),
        ((coreCoordMap a G pin).comp (rootToExterior a)).comp (markedCircleAtRoot a) =
          markedCircleInOld a G pin)),
    (``compareRight_obstructed_by_winding, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0) (G : GeometricTower Q 3) (pin : BlockPin G)
        (h41 : theorem41Strong) (L : Set (PortIndex Q 0))
        (f : C(↥(rootExterior (B7A.tree Q a)),loopCircle)),
        winding (f.comp (markedCircleAtRoot a)) ≠ 0 →
        (∀ w : Vertex (B7A.tree Q a) 1, outgoingLongitudeWinding a f w = 0) →
        ¬ Function.Bijective (compareRight h41 G pin L a)))]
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

