import B7ScaleSupport
import B7ScalePinned
import B7ScaleRelative
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Lean Elab Command
open Set Filter Topology Function
open scoped Manifold ContDiff
open Poincare4D Poincare4D.B7IdentityScale Poincare4D.B7RetainedScale Poincare4D.SmoothStageLead
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open Poincare4D.PlacementContractR3 (Stage GeometricTower RootTorus)
open Poincare4D.Row4Design (theorem41Strong)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.B7Theorem42Actual Poincare4D.B7Thinning
open Poincare4D.B7Parent (NormalDisk)
open Poincare4D.B7AngularRepair (Rooms)
open Poincare4D.B7OuterCollar (OuterRooms CylinderCoords identityRoom cylinderPoint)
open Poincare4D.SSRimCharts (rimChart)
open Poincare4D.InteriorHalfSpace (E4)
open DifferentialGeometry.Topology

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × Name × TSyntax `term) := #[
    (`B7ScaleRooms, ``extended_identity, ← `(
      ∀ {Q : LevelTree} (k : RootPort Q) (E : Extension Q k) {I : Rooms Q} (W : OuterRooms I)
        (q : loopCircle × NormalDisk (E.rooms.radius k)),
        (rootRooms Q).radius k - (W k).value/2 < ‖q.2.val‖ →
          point E.rooms k q ∈ identityRoom W k)),
    (`B7ScalePatch, ``chooseBand_support_lt, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} (W : OuterRooms I) (k : RootPort Q) (E : Extension Q k)
        {η : ℝ} (hη : 0 < η), 2*(chooseBand W k E hη).width < η)),
    (`B7ScalePatch, ``patchedScale, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
        (A : Band W k E) {c : ℝ}, 0 < c → c < 1 → RootScale Q (Retained Q))),
    (`B7ScaleRelative, ``scale_fixed_on_mark, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
        (A : Band W k E) (c : ℝ) (j : RootPort Q)
        (p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q j))),
        scaleFun A c (rootAttach Q j p) = (replacement (rootRooms Q)).scale (rootAttach Q j p))),
    (`B7ScaleActual, ``root_matches_child, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
        (A : Band W k E) {c : ℝ} (hc : 0 < c) (hc' : c < 1)
        (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0) (x : RootTorus (ChildTree h41 G pin a)),
        rootMap A hc hc' G (B7GraftPaste.attachInRoot Q (ChildTree h41 G pin) a x) =
          (actualPlacement h41 G pin).I.into (B7GraftSource.into Q (ChildTree h41 G pin) a 2
            (PlacementContractR3.rootMark (ChildTree h41 G pin a) 2 x)))),
    (`B7ScaleNative, ``strict_crossing_excluded, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
        (A : Band W k E) (τ υ : ℝ) (b : baseWindow A τ),
        rootIn Q (pointOf A τ b).val ∉
          (SSLeafCrossing.crossingPatch (B7OffSeam.oldHost (rootPort Q k)) υ).half.source)),
    (`B7ScaleOverlap, ``native_formula, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
        (A : Band W k E) (G : GeometricTower Q 3) (τ : ℝ) (b : baseWindow A τ) (t : unitInterval)
        {c : ℝ} (hc : 0 < c) (hc' : c < 1),
        rootMap A hc hc' G (cylinderPoint G (pointOf A τ b) t) =
          nativePoint A G τ (b,constTime c hc.le hc'.le t))),
    (`B7ScaleAtlas, ``rim_mem_overlapAtlas, ← `(
      ∀ {Q : LevelTree} (k : RootPort Q) (τ θ : ℝ),
        rimChart (collar Q k) τ θ ∈ (overlapAtlas Q).charts.atlas)),
    (`B7ScaleAtlas, ``scale_has_real_rim_read, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
        (A : Band W k E) (τ : ℝ) {c : ℝ} (hc : 0 < c) (hc' : c < 1),
        ∃ ρ : E4 → ℝ, ContDiff ℝ ∞ ρ ∧
          ∀ b : baseWindow A τ,
            ρ ((rimChart (collar Q k) τ 0) (rootIn Q (pointOf A τ b).val)).val =
              (patchedScale A hc hc').scale (pointOf A τ b))),
    (`B7ScalePinned, ``pinned_height, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
        (p : RootPositive Q) (t : unitInterval),
        BlockSpineConstruction.height (RootSign Q) (cylinderPoint G p t) = t.val)),
    (`B7ScalePinned, ``old_metric_smooth_iff, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
        (A : Band W k E) (τ : ℝ) (u : CylinderCoords), u.2 ≠ 0 →
          (ContDiffAt ℝ ∞ (B7OuterCollar.verticalFormula (oldMetricRead A τ)) u ↔
            ContDiffAt ℝ ∞ (oldMetricRead A τ) u.1))),
    (`B7ScaleAtlas, ``overlap_in_rim_atlas, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
        (A : Band W k E) (G : GeometricTower Q 3) (τ : ℝ) {c : ℝ}
        (hc : 0 < c) (hc' : c < 1) [ChartedSpace (EuclideanHalfSpace 4) (RootBlock Q)]
        (U : Set (RootBlock Q)) (V : Set CylinderCoords)
        (read : RootBlock Q → CylinderCoords)
        (targetCoords : CylinderCoords → EuclideanHalfSpace 4),
        ContMDiffOn (𝓡∂ 4) (𝓘(ℝ,CylinderCoords)) ∞ read U →
        ContMDiffOn (𝓘(ℝ,CylinderCoords)) (𝓡∂ 4) ∞ targetCoords V →
        MapsTo (B7OuterCollar.verticalFormula (fun _ => c) ∘ read) U V →
        MapsTo targetCoords V (rimChart (collar Q k) τ 0).target →
        (∀ x ∈ U, ∃ (b : baseWindow A τ) (t : unitInterval),
          x = cylinderPoint G (pointOf A τ b) t ∧ read x = (b.val,t.val)) →
        (∀ (b : baseWindow A τ) (t : unitInterval), (b.val,t.val) ∈ V →
          nativePoint A G τ (b,t) ∈ (rimChart (collar Q k) τ 0).source ∧
            targetCoords (b.val,t.val) = (rimChart (collar Q k) τ 0) (nativePoint A G τ (b,t))) →
        letI := (overlapAtlas Q).charts
        ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (rootMap A hc hc' G) U)),
    (`B7ScaleSupport, ``actual_overlap_open, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
        (A : Band W k E) (G : GeometricTower Q 3) (τ d : ℝ), d ≤ windowSize A →
          IsOpen (overlapBlock A G τ '' nativeDomain A τ d)))]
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

  let modules := #[`B7ScaleRooms, `B7ScalePatch, `B7ScaleActual, `B7ScaleNative, `B7ScaleOverlap,
    `B7ScaleRelative, `B7ScalePinned, `B7ScaleAtlas, `B7ScaleSupport]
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
    (`B7ParentPatches, ``B7Parent.closedImage_eq_fundamental),
    (`B7RetainedPatches, ``point_retained_iff),
    (`B7RetainedPaste, ``replacement),
    (`B7BendRoot, ``B7AngularRepair.rootThinningWithMotionScale),
    (`B7OuterRooms, ``B7OuterCollar.move_eq_id_on_room),
    (`B7OuterActual, ``B7OuterCollar.root_matches_child),
    (`B7OuterChart, ``B7OuterCollar.vertical_rank),
    (`B7OffSeamChart, ``B7OffSeam.oldCoordinates_rep),
    (`SSRimCharts, ``SSRimCharts.rimChart_apply_val),
    (`SSRimRounding, ``SSRimRounding.roundedSeam),
    (`CylinderPieces, ``BlockSpineConstruction.height_product),
    (`BlockSpineInstances, ``BlockSpineInstances.blockSpine)]
  for (moduleName, name) in suppliers do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless visited.contains name &&
        (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing genuine supplier {name}"
    logInfo m!"SUPPLIER_PASS {moduleName} {name}"
  logInfo m!"INHERITED_RUNTIME_OVERRIDES {overrides}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={visited.size} axioms={axioms.toList}"
