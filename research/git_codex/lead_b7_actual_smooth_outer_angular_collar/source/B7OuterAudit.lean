import B7OuterChart
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Lean Elab Command
open Set Filter Topology Function
open scoped Manifold ContDiff
open Poincare4D Poincare4D.B7OuterCollar Poincare4D.B7RetainedScale Poincare4D.SmoothStageLead
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open Poincare4D.PlacementContractR3 (Stage GeometricTower RootTorus)
open Poincare4D.Row4Design (theorem41Strong)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.B7Theorem42Actual Poincare4D.B7Thinning
open Poincare4D.B7Parent (NormalDisk)
open Poincare4D.B7AngularRepair (Rooms linearTime)
open DifferentialGeometry.Topology

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × Name × TSyntax `term) := #[
    (`B7OuterProfile, ``radius_deriv_pos, ← `(
      ∀ {δ R ε e lam t : ℝ}, 0 < δ → δ < R → 0 < ε → 0 < e → δ + ε < R-e →
        0 < lam → lam ≤ 1 → t ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ,
          0 < deriv (fun x => radius δ R ε e lam (t,x)) r)),
    (`B7OuterProfile, ``outer_deriv_lower, ← `(
      ∀ {δ R e lam t : ℝ}, 0 < e → 0 ≤ defect δ R lam t → ∀ r : ℝ,
        1 ≤ deriv (fun x => B7OuterCollar.outerRadius δ R e lam (t,x)) r)),
    (`B7OuterDisk, ``normal_smooth, ← `(
      ∀ {δ R ε e : ℝ}, 0 < δ → 0 < ε → 0 < e → δ + ε < R-e →
        ∀ lam : ℝ, ContDiff ℝ ∞ (normal δ R ε e lam))),
    (`B7OuterTiles, ``chooseOuter_lt, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} {η : ℝ} (hη : 0 < η) (k : RootPort Q),
        (chooseOuter (I := I) hη k).value < η)),
    (`B7OuterRooms, ``windows_disjoint, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} (W : OuterRooms I) (k j : RootPort Q),
        Disjoint (outerWindow W k) (B7AngularRepair.bendWindow I j))),
    (`B7OuterRooms, ``isOpen_identityRoom, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} (W : OuterRooms I) (k : RootPort Q),
        IsOpen (identityRoom W k))),
    (`B7OuterRooms, ``boundary_mem_identityRoom, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} (W : OuterRooms I) (k : RootPort Q)
        (q : loopCircle × NormalDisk ((rootRooms Q).radius k)),
        ‖q.2.val‖ = (rootRooms Q).radius k → point (rootRooms Q) k q ∈ identityRoom W k)),
    (`B7OuterActual, ``frontier_subset_identityRoom, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} (W : OuterRooms I) (k : RootPort Q),
        frontier (carrier (rootRooms Q) k) ⊆ identityRoom W k)),
    (`B7OuterActual, ``scale_eq_metric_on_identityRoom, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} {η : ℝ} (hη : 0 < η) (k : RootPort Q) (p : RootPositive Q),
        p ∈ identityRoom (chooseOuter (I := I) hη) k →
          (replacement (rootRooms Q)).scale p = (OldScale Q).scale p)),
    (`B7OuterActual, ``root_matches_child, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} (W : OuterRooms I) (h41 : theorem41Strong)
        (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 0)
        (x : RootTorus (ChildTree h41 G pin a)),
        rootMap W G (B7GraftPaste.attachInRoot Q (ChildTree h41 G pin) a x) =
          (actualPlacement h41 G pin).I.into (B7GraftSource.into Q (ChildTree h41 G pin) a 2
            (PlacementContractR3.rootMark (ChildTree h41 G pin a) 2 x)))),
    (`B7OuterActual, ``root_on_identityRoom, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} (W : OuterRooms I) (G : GeometricTower Q 3) (k : RootPort Q)
        (p : RootPositive Q) (t : unitInterval), p ∈ identityRoom W k →
          rootMap W G (cylinderPoint G p t) = rootIn Q (cylinderPoint G p (newTime p t)))),
    (`B7OuterActual, ``retained_preimage_eq, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} (W : OuterRooms I) (k : RootPort Q) (u : unitInterval)
        (q : loopCircle × NormalDisk ((rootRooms Q).radius k)),
        ((motion W).move (u,point (rootRooms Q) k q)).2 ∈ Retained Q ↔
          ((B7AngularRepair.repairedMotion I).move (u,point (rootRooms Q) k q)).2 ∈ Retained Q)),
    (`B7OuterChart, ``vertical_rank, ← `(
      ∀ {ρ : ℝ × ℂ → ℝ} {p : CylinderCoords}, ContDiffAt ℝ ∞ ρ p.1 → 0 < ρ p.1 →
        Injective (fderiv ℝ (verticalFormula ρ) p))),
    (`B7OuterChart, ``overlap_contMDiffOn, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} (W : OuterRooms I)
        (G : GeometricTower Q 3) (k : RootPort Q)
        [ChartedSpace (EuclideanHalfSpace 4) (RootBlock Q)]
        [ChartedSpace (EuclideanHalfSpace 4) (Stage Q 3)]
        (U : Set (RootBlock Q)) (V : Set CylinderCoords) (K : Set (ℝ × ℂ))
        (coord : RootPositive Q → ℝ × ℂ) (read : RootBlock Q → CylinderCoords)
        (write : CylinderCoords → Stage Q 3) (ρ : ℝ × ℂ → ℝ),
        IsOpen K → ContDiffOn ℝ ∞ ρ K →
        ContMDiffOn (𝓡∂ 4) (𝓘(ℝ,CylinderCoords)) ∞ read U →
        ContMDiffOn (𝓘(ℝ,CylinderCoords)) (𝓡∂ 4) ∞ write V →
        MapsTo (Prod.fst ∘ read) U K → MapsTo (verticalFormula ρ ∘ read) U V →
        (∀ x ∈ U, ∃ (p : RootPositive Q) (t : unitInterval),
          p ∈ identityRoom W k ∧ x = cylinderPoint G p t ∧
          read x = (coord p,t.val) ∧ ρ (coord p) = (replacement (rootRooms Q)).scale p) →
        (∀ p ∈ identityRoom W k, ∀ t : unitInterval, (coord p,t.val) ∈ V →
          write (coord p,t.val) = rootIn Q (cylinderPoint G p t)) →
        ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (rootMap W G) U))]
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

  let modules := #[`B7OuterProfile, `B7OuterDisk, `B7OuterTiles, `B7OuterMotion,
    `B7OuterRooms, `B7OuterActual, `B7OuterChart]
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
    (`B7BendProfile, ``B7AngularRepair.radius),
    (`B7BendProfile, ``B7AngularRepair.radius_deriv_pos),
    (`B7BendDisk, ``B7AngularRepair.normal_smooth),
    (`B7BendMotion, ``B7AngularRepair.repairedMotion),
    (`B7BendMotion, ``B7AngularRepair.retained_preimage),
    (`B7BendRoot, ``B7AngularRepair.rootThinningWithMotionScale),
    (`B7BendActual, ``B7AngularRepair.repairedRoot_matches_child),
    (`B7BendActual, ``B7AngularRepair.repairedRoot_native_localized),
    (`B7RetainedPatches, ``point_retained_iff),
    (`B7RetainedPaste, ``replacement_outer),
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
