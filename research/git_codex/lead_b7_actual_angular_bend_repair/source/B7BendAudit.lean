import B7BendActual
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Lean Elab Command
open Set Filter Topology Function
open scoped Manifold ContDiff
open Poincare4D Poincare4D.B7AngularRepair Poincare4D.B7RetainedScale Poincare4D.SmoothStageLead
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open Poincare4D.PlacementContractR3 (Stage GeometricTower RootTorus)
open Poincare4D.Row4Design (theorem41Strong)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.B7Theorem42Actual Poincare4D.B7Thinning
open Poincare4D.B7Parent (NormalDisk)
open DifferentialGeometry.Topology

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × Name × TSyntax `term) := #[
    (`B7BendProfile, ``radius_smooth, ← `(
      ∀ (δ R ε lam : ℝ), ContDiff ℝ ∞ (radius δ R ε lam))),
    (`B7BendProfile, ``radius_deriv_pos, ← `(
      ∀ {δ R ε lam t : ℝ}, 0 < δ → δ < R → 0 < ε → 0 < lam → lam ≤ 1 →
        t ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < deriv (fun x => radius δ R ε lam (t,x)) r)),
    (`B7BendDisk, ``normal_left_margin, ← `(
      ∀ {δ R ε lam t : ℝ} {z : ℂ}, 0 < ε → ‖z‖ ≤ δ + ε/2 →
        normal δ R ε lam (t,z) = linearTime lam t • z)),
    (`B7BendTiles, ``chooseWidths_lt, ← `(
      ∀ (Q : LevelTree) {η : ℝ} (hη : 0 < η) (k : RootPort Q),
        (chooseWidths Q hη k).value < η)),
    (`B7BendMotion, ``rootAttach_reaches_bend, ← `(
      ∀ {Q : LevelTree} (k : RootPort Q),
        ∃ p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k)),
          ∃ (τ : ℝ) (z : NormalDisk ((rootRooms Q).radius k)),
            ‖z.val‖ = delta Q k ∧ rootAttach Q k p = point (rootRooms Q) k ((τ : loopCircle),z))),
    (`B7BendMotion, ``retained_preimage, ← `(
      ∀ {Q : LevelTree} (W : Rooms Q) (k : RootPort Q) (u : unitInterval)
        (q : loopCircle × NormalDisk ((rootRooms Q).radius k)),
        let L := linearTime (half Q (rootPort Q k)) u.val
        let cut := seamRadius Q k / L
        cut ≤ delta Q k ∧
          (((repairedMotion W).move (u,point (rootRooms Q) k q)).2 ∈ Retained Q ↔ ‖q.2.val‖ ≤ cut) ∧
          (u = 1 → cut = delta Q k))),
    (`B7BendMotion, ``move_agrees_on_mark, ← `(
      ∀ {Q : LevelTree} (W : Rooms Q) (u : unitInterval) (k : RootPort Q)
        (p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k))),
        (repairedMotion W).move (u,rootAttach Q k p) =
          (B7OffSeam.cylinderMotion (Q := Q)).move (u,rootAttach Q k p))),
    (`B7BendActual, ``outer_identity_incompatible, ← `(
      ∀ {Q : LevelTree} (W : Rooms Q) (k : RootPort Q) (u : unitInterval), 0 < u.val →
        ∀ f : ℝ → ℝ,
        (∀ r ∈ Icc (delta Q k + (W k).value) ((rootRooms Q).radius k),
            f r = B7Parent.radialRadius (delta Q k) ((rootRooms Q).radius k)
              (linearTime (half Q (rootPort Q k)) u.val) r) →
          ¬ ∃ b < (rootRooms Q).radius k, ∀ r ∈ Icc b ((rootRooms Q).radius k), f r = r)),
    (`B7BendActual, ``repairedRoot_matches_child, ← `(
      ∀ {Q : LevelTree} (W : Rooms Q) (h41 : theorem41Strong) (G : GeometricTower Q 3)
        (pin : BlockPin G) (a : PortIndex Q 0) (x : RootTorus (ChildTree h41 G pin a)),
        repairedRootMap W G (B7GraftPaste.attachInRoot Q (ChildTree h41 G pin) a x) =
          (actualPlacement h41 G pin).I.into (B7GraftSource.into Q (ChildTree h41 G pin) a 2
            (PlacementContractR3.rootMark (ChildTree h41 G pin a) 2 x)))),
    (`B7BendActual, ``move_agrees_off_bendWindows, ← `(
      ∀ {Q : LevelTree} (W : Rooms Q) (u : unitInterval) (p : RootPositive Q),
        (∀ k, p ∉ bendWindow W k) →
          (repairedMotion W).move (u,p) = (B7OffSeam.cylinderMotion (Q := Q)).move (u,p))),
    (`B7BendActual, ``native_smooth, ← `(
      ∀ {δ ε : ℝ}, 0 < δ → 0 < ε → ∀ R lam : ℝ, ContDiff ℝ ∞ (native δ R ε lam))),
    (`B7BendActual, ``native_at_bend, ← `(
      ∀ {Q : LevelTree} {η : ℝ} (hη : 0 < η) (G : GeometricTower Q 3) (k : RootPort Q) (τ : ℝ)
        (z : NormalDisk ((rootRooms Q).radius k)) (t : unitInterval),
        ‖z.val‖ ≤ delta Q k + (chooseWidths Q hη k).value →
        let W := chooseWidths Q hη
        let D := rootRooms Q
        let S := rootSpine G
        let p := point D k ((τ : loopCircle),z)
        let z' := newDisk W k t z
        let b := point D k ((τ : loopCircle),z')
        let t' := scaledTime (replacement D).scale (replacement D).pos (replacement D).le_one (b,t)
        repairedRootMap W G (S.cylinder (mappingCylinderProduct S.collapse (p,t))) =
          rootIn Q (S.cylinder (mappingCylinderProduct S.collapse (b,t'))) ∧
        native (delta Q k) (D.radius k) (W k).value (half Q (rootPort Q k)) (τ,z.val,t.val) =
          (τ,z'.val,t'.val)))]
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

  let modules := #[`B7BendProfile, `B7BendDisk, `B7BendTiles, `B7BendMotion, `B7BendRoot, `B7BendActual]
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
    (`B7ParentIsotopy, ``B7Parent.radialRadius),
    (`B7ParentPatches, ``B7Parent.exists_zeroRead_mark),
    (`B7RootMotion, ``rootMotion),
    (`B7RootOverlap, ``RootThinning.old_overlap),
    (`B7RetainedRoot, ``rootThinningWithScale),
    (`B7RetainedAngular, ``motion_point),
    (`B7RetainedPatches, ``point_retained_iff),
    (`B7RetainedPaste, ``replacement_inner),
    (`B7RetainedActual, ``replacedRoot_matches_child),
    (`B7RetainedActual, ``replacedRoot_affine_excluded),
    (`B7OffSeamObstruction, ``B7OffSeam.affine_coordinates),
    (`B7Theorem42ActualPlacement, ``actualPlacement),
    (`Mathlib.Analysis.SpecialFunctions.SmoothTransition, ``Real.smoothTransition.contDiff)]
  for (moduleName, name) in suppliers do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless visited.contains name &&
        (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing genuine supplier {name}"
    logInfo m!"SUPPLIER_PASS {moduleName} {name}"
  logInfo m!"INHERITED_RUNTIME_OVERRIDES {overrides}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={visited.size} axioms={axioms.toList}"
