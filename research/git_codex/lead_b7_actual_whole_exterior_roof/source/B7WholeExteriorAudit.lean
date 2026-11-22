import B7WholeExteriorPieces
import Lean

/-! Exact contracts and a safety and axiom check of the complete owned dependency closure. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open Lean Elab Command
open Set Function Topology
open scoped ContinuousMap
open Poincare4D Poincare4D.B7WholeExterior
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open Poincare4D.PlacementContractR3 (Stage GeometricTower lowerSpine)
open Poincare4D.Thm51Rows34 (upperPart)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.Row4Design (theorem41Strong branchSet)
open Poincare4D.B7Thinning Poincare4D.B7Theorem42Actual Poincare4D.B7Exterior
open Poincare4D.ActualPlumbingMappingCylinder (PositiveTime)
open Poincare4D.ActualLowSpinePi1Proof (rayHomeo)
open Poincare4D.GlobalSelfPlumbing (normalRadius)
open DifferentialGeometry.Topology

run_cmd do
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × TSyntax `term) := #[
    (``pinned_cylinder_ray, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3), BlockPin G →
        ∀ (p : RootPositive Q) (t : unitInterval),
          (rootSpine G).cylinder (mappingCylinderProduct (rootSpine G).collapse (p,t)) =
            ActualKinkyBlockMappingCylinder.blockRay (B7Roof.sign Q) (p,t))),
    (``rootMap_ray_iff, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3), BlockPin G → ∀ (K : Collars Q)
        (p : RootPositive Q) (t : unitInterval), 0 < (t : ℝ) →
          (B7Roof.rootBlock Q (ActualKinkyBlockMappingCylinder.blockRay (B7Roof.sign Q) (p,t)) ∈
            range (rootMap G K) ↔ (t : ℝ) ≤ (thinningScale Q).scale p))),
    (``oldRoot_inter_child, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (K : Collars Q) (k : RootPort Q),
          range (B7Roof.rootBlock Q) ∩ range (childMap h41 G pin K (rootPort Q k)) =
            newAttach Q (half Q) (half_pos Q) (half_lt_one Q) k)),
    (``ray_misses_upper, ← `(
      ∀ {Q : LevelTree} (p : RootPositive Q) (t : PositiveTime), (t : ℝ) < 1 →
        B7Roof.rootBlock Q (rayHomeo (B7Roof.sign Q) (p,t)).val ∉ upperPart Q 3)),
    (``motion_avoids, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (u : unitInterval) (x : (actualPlacement h41 G pin).I.Outside),
          ((B7Roof.actualDeformation G pin).motion
            (u, (actualPlacement h41 G pin).I.outsideInclusion G.spines
              (lowerSpine_subset h41 G pin) x)).val ∈
            (range (actualPlacement h41 G pin).I.into)ᶜ)),
    (``actualRestrictedDeformation, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G),
        RetractionTrack (range (actualPlacement h41 G pin).I.into)ᶜ
          (B7Roof.roof Q ∩ (range (actualPlacement h41 G pin).I.into)ᶜ))),
    (``track_comparison, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (u : unitInterval) (x : (actualPlacement h41 G pin).I.Outside),
          (actualPlacement h41 G pin).I.outsideInclusion G.spines (lowerSpine_subset h41 G pin)
              ((actualRestrictedDeformation h41 G pin).track (u,x)) =
            (B7Roof.actualDeformation G pin).motion (u, (actualPlacement h41 G pin).I.outsideInclusion
              G.spines (lowerSpine_subset h41 G pin) x))),
    (``inclusion_comparison, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G),
        ((actualPlacement h41 G pin).I.outsideInclusion G.spines (lowerSpine_subset h41 G pin)).comp
            (ContinuousMap.inclusion (actualRestrictedDeformation h41 G pin).included) =
          (B7Roof.actualDeformation G pin).inclusion.comp (roofInclusion h41 G pin))),
    (``retraction_comparison, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G),
        (roofInclusion h41 G pin).comp (actualRestrictedDeformation h41 G pin).retraction =
          (B7Roof.actualDeformation G pin).retract.comp
            ((actualPlacement h41 G pin).I.outsideInclusion G.spines (lowerSpine_subset h41 G pin)))),
    (``childExterior_eq, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0),
          (branchSet Q 2 a \ range (childMap h41 G pin (certifiedCollars Q) a)) =
            branchSet Q 2 a ∩ (range (actualPlacement h41 G pin).I.into)ᶜ)),
    (``restrictedRoof_pieces, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G),
        B7Roof.roof Q ∩ (range (actualPlacement h41 G pin).I.into)ᶜ =
          (B7Roof.positiveFace Q \ ((⋃ k, newAttach Q (half Q) (half_pos Q) (half_lt_one Q) k) ∪
            B7Roof.rootBlock Q '' (ActualReembeddingContract.positiveBoundary (B7Roof.sign Q) ∩
              PlacementContract.negativeFace (RootSign Q)))) ∪
            ⋃ a, (branchSet Q 2 a \ range (childMap h41 G pin (certifiedCollars Q) a)))),
    (``positive_inter_child_annulus, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (k : RootPort Q), positiveExterior Q ∩
          (branchSet Q 2 (rootPort Q k) \ range (childMap h41 G pin (certifiedCollars Q) (rootPort Q k))) =
          (fun p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k)) =>
            B7Roof.rootBlock Q (rootAttach Q k p).val) ''
            {p | (1 / 2 : ℝ) * normalRadius < ‖(p.2 : ℂ)‖}))]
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
  for moduleName in #[`B7WholeExteriorRay, `B7WholeExteriorOverlap, `B7WholeExteriorRoof,
      `B7WholeExteriorPieces] do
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
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Nonstandard transitive axioms for {name}: {axioms}"
    logInfo m!"OWNED_PASS {name} private={isPrivateName name} axioms={axioms}"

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
  unless allowed.all axioms.contains do
    throwError "Unexpected closure axiom set {axioms.toList}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={seen.size} axioms={axioms.toList}"
