import B7RetainedChart
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Lean Elab Command
open Set Filter Topology Function
open scoped Manifold ContDiff
open Poincare4D Poincare4D.B7RetainedScale Poincare4D.SmoothStageLead
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Poincare4D.PlacementContractR3 (Stage GeometricTower RootTorus)
open Poincare4D.GlobalSelfPlumbing (Ambient)
open Poincare4D.Row4Design (theorem41Strong)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.B7Theorem42Actual Poincare4D.B7Thinning
open Poincare4D.B7Parent (NormalDisk)
open Poincare4D.B7RimGerm (graftPortSeam)
open Poincare4D.B7SectorSplice (Scale Fits tube lift)
open Poincare4D.B7FullRim (placedRadius)
open Poincare4D.SSRimCharts (forwardNormal)
open DifferentialGeometry.Topology

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × Name × TSyntax `term) := #[
    (`B7RetainedRoot, ``rootThinningWithScale, ← `(
      ∀ {Q : LevelTree} (lam : PortIndex Q 0 → ℝ) (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1)
        (G : GeometricTower Q 3) {B : StageBase Q 3}
        (C : ∀ i : B7Parent.RootSeam Q 3, SeamCollar B i.val),
        RootScale Q (retained Q lam hp hl) → RootThinning lam hp hl G)),
    (`B7RetainedRoot, ``rootThinningWithScale_metric, ← `(
      ∀ {Q : LevelTree} (lam : PortIndex Q 0 → ℝ) (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1)
        (G : GeometricTower Q 3) {B : StageBase Q 3}
        (C : ∀ i : B7Parent.RootSeam Q 3, SeamCollar B i.val),
        rootThinningWithScale lam hp hl G C
          (rootScale Q (retained Q lam hp hl) (isCompact_retained Q lam hp hl)) =
            rootThinning lam hp hl G C)),
    (`B7RetainedPatches, ``point_retained_iff, ← `(
      ∀ {Q : LevelTree} (D : RootRooms Q) (k : RootPort Q)
        (p : loopCircle × NormalDisk (D.radius k)),
        point D k p ∈ retained Q (half Q) (half_pos Q) (half_lt_one Q) ↔
          ‖p.2.val‖ ≤ (rootSeam Q k).delta / 2)),
    (`B7RetainedPaste, ``replacement, ← `(
      ∀ {Q : LevelTree}, RootRooms Q → RootScale Q (retained Q (half Q) (half_pos Q) (half_lt_one Q)))),
    (`B7RetainedPaste, ``replacement_outer, ← `(
      ∀ {Q : LevelTree} (D : RootRooms Q) (k : RootPort Q)
        (p : loopCircle × NormalDisk (D.radius k)),
        outerRadius D k ≤ ‖p.2.val‖ →
          (replacement D).scale (point D k p) = (B7OffSeam.cylinderScale (Q := Q)).scale (point D k p))),
    (`B7RetainedActual, ``replacedRootSpineFixed, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3), B7GraftSource.RootSpineFixed G (replacedRootMap G))),
    (`B7RetainedActual, ``replacedRoot_matches_child, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3)
        (pin : BlockPin G) (a : PortIndex Q 0) (x : RootTorus (ChildTree h41 G pin a)),
        replacedRootMap G (B7GraftPaste.attachInRoot Q (ChildTree h41 G pin) a x) =
          (actualPlacement h41 G pin).I.into (B7GraftSource.into Q (ChildTree h41 G pin) a 2
            (PlacementContractR3.rootMark (ChildTree h41 G pin a) 2 x)))),
    (`B7RetainedActual, ``replacedRoot_affine_excluded, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3)
        (pin : BlockPin G) (k : RootPort Q) {B' : StageBase (B7OffSeam.OldSource h41 G pin) 3}
        (C' : SeamCollar B' (graftPortSeam Q (ChildTree h41 G pin) 2 (rootPort Q k)))
        {P : Scale} {η : ℝ}, Fits P C' (collar Q k) (placedRadius (rootPort Q k)) η →
        ∀ {q : Ambient}, q ∈ tube C' η →
        P.b ≤ ‖forwardNormal (graftPortSeam Q (ChildTree h41 G pin) 2 (rootPort Q k)).delta q‖ →
        q.1.im = 0 →
        (graftPortSeam Q (ChildTree h41 G pin) 2 (rootPort Q k)).delta < ‖q.2‖ →
        (collar Q k).Γ (lift P (graftPortSeam Q (ChildTree h41 G pin) 2 (rootPort Q k)).delta
          (placedRadius (rootPort Q k)) q) ∉ range (replacedRootMap G))),
    (`B7RetainedActual, ``actual_chart_flat, ← `(
      ∀ {Q : LevelTree} (D : RootRooms Q) (k : RootPort Q),
        ∃ f : ℝ × ℂ → ℝ, ContDiff ℝ ∞ f ∧
          ∀ (τ : ℝ) (z : NormalDisk (D.radius k)), ‖z.val‖ < innerRadius D k →
            f (τ,z.val) = (replacement D).scale (point D k ((τ : loopCircle),z)))),
    (`B7RetainedFlat, ``nativeFlat_smooth, ← `(
      ∀ (r lam : ℝ), ContDiff ℝ ∞ (nativeFlat r lam))),
    (`B7RetainedActual, ``native_inner_cylinder, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3) (k : RootPort Q) (τ : ℝ)
        (z : NormalDisk ((rootRooms Q).radius k)) (t : unitInterval),
        ‖z.val‖ ≤ (rootSeam Q k).delta →
        let D := rootRooms Q
        let S := rootSpine G
        let p := point D k ((τ : loopCircle),z)
        let z' := movedNormal k t z
        let b := point D k ((τ : loopCircle),z')
        let t' := scaledTime (replacement D).scale (replacement D).pos (replacement D).le_one (b,t)
        replacedRootMap G (S.cylinder (mappingCylinderProduct S.collapse (p,t))) =
          rootIn Q (S.cylinder (mappingCylinderProduct S.collapse (b,t'))) ∧
          nativeFlat ((rootSeam Q k).delta / 2) (half Q (rootPort Q k)) (τ,z.val,t.val) =
            (τ,z'.val,t'.val))),
    (`B7RetainedChart, ``replacement_contMDiffOn, ← `(
      ∀ {Q : LevelTree} (D : RootRooms Q) (k : RootPort Q)
        [ChartedSpace (ℝ × ℂ) (RootPositive Q)]
        (e : OpenPartialHomeomorph (RootPositive Q) (ℝ × ℂ)),
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, ℝ × ℂ)) ∞ (RootPositive Q) →
        (∀ p ∈ e.source, ∃ (τ : ℝ) (z : NormalDisk (D.radius k)),
          ‖z.val‖ < innerRadius D k ∧ e p = (τ,z.val) ∧
            p = point D k ((τ : loopCircle),z)) →
        ContMDiffOn (𝓘(ℝ, ℝ × ℂ)) (𝓘(ℝ, ℝ)) ∞ (replacement D).scale e.source))]
  let binderInfos := fun (type : Expr) => Id.run do
    let mut type := type
    let mut infos : Array BinderInfo := #[]
    while let .forallE _ _ body info := type.consumeMData do
      infos := infos.push info
      type := body
    return infos
  for (moduleName, name, syntaxType) in contracts do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
    unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {name}"
    let some info := env.find? name | throwError "Missing declaration {name}"
    let expected ← liftTermElabM do
      let type ← Term.elabType syntaxType
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    let actual ← liftTermElabM <| Meta.whnf info.type
    unless info.levelParams.isEmpty && !expected.hasMVar &&
        binderInfos actual == binderInfos expected &&
        (← liftTermElabM <| Meta.isDefEq actual expected) do
      throwError "Exact type mismatch for {name}:\nactual: {actual}\nexpected: {expected}"
    logInfo m!"EXACT_TYPE_PASS {name}"

  let modules := #[`B7RetainedRoot, `B7RetainedPatches, `B7RetainedFlat,
    `B7RetainedPaste, `B7RetainedAngular, `B7RetainedActual, `B7RetainedChart]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  for moduleName in modules do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing import {moduleName}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {moduleName}"
    let mut owned : Nat := 0
    for name in data.constNames do
      let some origin := env.getModuleIdxFor? name | throwError "Missing owned origin {name}"
      let some info := env.find? name | throwError "Missing owned constant {name}"
      if origin.toNat != idx.toNat then
        -- Lean may serialize a lazily generated equation again in a consumer.
        -- Accept the extra export only if its original owner is in this audit
        -- and its raw type, body and safety flags equal the audited declaration.
        let some raw := data.constants.find? (fun decl => decl.name == name)
          | throwError "Missing raw duplicate {name}"
        unless modules.any (fun mod => (env.getModuleIdx? mod).map ModuleIdx.toNat == some origin.toNat) &&
            raw.isTheorem && info.isTheorem && raw.type == info.type &&
            raw.levelParams == info.levelParams && raw.value? true == info.value? true &&
            !raw.isUnsafe && !raw.isPartial do
          throwError "Unexpected owned origin or different duplicate for {name}"
        logInfo m!"IDENTICAL_GENERATED_EXPORT {moduleName} {name}"
      else
        if info.isAxiom || info.isUnsafe || info.isPartial ||
            (Lean.Compiler.getImplementedBy? env name).isSome then
          throwError "Unaccepted owned declaration {name}"
        let axioms ← collectAxioms name
        unless axioms.all allowed.contains do
          throwError "Nonstandard transitive axioms for {name}: {axioms}"
        logInfo m!"OWNED_PASS {name} private={isPrivateName name} axioms={axioms}"
        roots := roots.push name
        owned := owned + 1
    logInfo m!"MODULE_PASS {moduleName} owned={owned}"

  let mut pending := roots
  let mut visited : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut overrides : Array Name := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless visited.contains name do
      visited := visited.insert name
      if #[`Poincare4D.Row4Design.Graft, `Poincare4D.Row4Design.graftTarget,
          `Poincare4D.Row4Design.theorem42Strong, `Poincare4D.Row4Design.graftPi1Target].contains name then
        throwError "Unexpected whole-graft dependency {name}"
      let some info := env.find? name | throwError "Missing closure constant {name}"
      if info.isUnsafe || info.isPartial then
        throwError "Unaccepted closure declaration {name}"
      if (Lean.Compiler.getImplementedBy? env name).isSome then
        overrides := overrides.push name
      if info.isAxiom then
        unless allowed.contains name do
          throwError "Nonstandard closure axiom {name}"
        axioms := axioms.insert name
      let values := match info with
        | .thmInfo value => #[value.value]
        | .defnInfo value => #[value.value]
        | .opaqueInfo value => #[value.value]
        | .recInfo value => value.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match info with
        | .inductInfo value => value.all ++ value.ctors
        | .ctorInfo value => [value.induct]
        | .recInfo value => value.all ++ value.rules.map RecursorRule.ctor
        | _ => []
      for dependency in structural do
        unless visited.contains dependency do
          pending := pending.push dependency
      for expression in values.push info.type do
        for dependency in expression.getUsedConstants do
          unless visited.contains dependency do
            pending := pending.push dependency
  unless allowed.all axioms.contains do
    throwError "Unexpected closure axiom set {axioms.toList}"
  let suppliers : Array (Name × Name) := #[
    (`B7Theorem42ActualPlacement, ``actualPlacement),
    (`B7RootThinning, ``rootThinning),
    (`B7RootOverlap, ``RootThinning.old_overlap),
    (`B7RootPatchFamily, ``rootTiles),
    (`B7RootMotion, ``rootMotion),
    (`B7ParentPatchCoordinates, ``B7Parent.patchCoordinates),
    (`B7ParentPatches, ``B7Parent.exists_simultaneous_expanded_parentPatches),
    (`B7ParentIsotopy, ``B7Parent.radialIsotopy_coordinates),
    (`B7CylinderMotion, ``verticalCylinder_product),
    (`B7OffSeamObstruction, ``B7OffSeam.old_root_depthZero_bound),
    (`Mathlib.Analysis.SpecialFunctions.SmoothTransition, ``Real.smoothTransition.contDiff)]
  for (moduleName, name) in suppliers do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless visited.contains name &&
        (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing genuine supplier {name}"
    logInfo m!"SUPPLIER_PASS {moduleName} {name}"
  logInfo m!"INHERITED_RUNTIME_OVERRIDES {overrides}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={visited.size} axioms={axioms.toList}"
