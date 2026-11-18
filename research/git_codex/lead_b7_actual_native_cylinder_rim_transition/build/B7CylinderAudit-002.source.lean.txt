import B7CylinderArmPatch
import B7CylinderStageConsumer
import B7CylinderCompare
import B7CylinderSupport
import B7CylinderTie
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Lean Elab Command
open Set Filter Topology Function
open scoped ContDiff Manifold
open Poincare4D
open Poincare4D.B7CylinderRim Poincare4D.SmoothStageLead Poincare4D.B7Thinning
open Poincare4D.B7RetainedScale Poincare4D.B7IdentityScale
open Poincare4D.B7OuterCollar (CylinderCoords OuterRooms cylinderPoint)
open Poincare4D.B7AngularRepair (Rooms)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree)
open Poincare4D.PlacementContractR3 (Stage GeometricTower physicalBoundary)
open Poincare4D.GlobalSelfPlumbing (Ambient)
open Poincare4D.InteriorHalfSpace (E4)
open Poincare4D.SSRimCharts (rimChart polar)
open Poincare4D.ThreeStageSmoothAtlas (blockSrc)
open Poincare4D.BlockSpineConstruction (localCoordinates localRun localRim)
open DifferentialGeometry.Topology

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × Name × TSyntax `term) := #[
    (`B7CylinderModel, ``outside_rank, ← `(
      ∀ {θ : ℝ} {p : CylinderCoords}, p ∈ angleRoom θ →
        Injective (fderiv ℝ outsideForward p))),
    (`B7CylinderModel, ``arm_rank, ← `(
      ∀ {θ : ℝ} {p : CylinderCoords}, p ∈ armRoom θ →
        Injective (fderiv ℝ armForward p))),
    (`B7CylinderTransition, ``outside_transition, ← `(
      ∀ {Q : LevelTree} (k : RootPort Q) (τ θ α₀ : ℝ) (v : CylinderCoords),
        v ∈ angleRoom α₀ →
        ∀ hv : outsideForward v ∈ blockSrc (none : CarrierLabel Q),
          carrierPoint (none : CarrierLabel Q) ⟨outsideForward v,hv⟩ ∈
            (rimChart (collar Q k) τ θ).source →
          LocalRead (toRim none k τ θ outsideForward)
            (fromRim none k τ θ (outsideInverse α₀)) v)),
    (`B7CylinderArms, ``strict_arm_stage_read, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
        (p : RootPositive Q) (t : unitInterval), t.val < 1 →
        ∀ (u : FiniteKinkPlumbing.LocalPatches (RootSign Q)) (s : Bool),
          p.val = FiniteKinkPlumbing.localsInclusion (RootSign Q) u →
          ∀ α : ℝ,
            (localCoordinates (RootSign Q u.1) (localRun (RootSign Q) t u).2 : Ambient) =
              armOrient s (armForward ((α,((armOrient s)
                (localCoordinates (RootSign Q u.1) u.2 : Ambient)).1),t.val)) →
            let v : CylinderCoords := ((α,((armOrient s)
              (localCoordinates (RootSign Q u.1) u.2 : Ambient)).1),t.val)
            ∃ hb : armCarrierForward (u.1,s) v ∈ blockSrc (some (u.1,s)),
              rootIn Q (cylinderPoint G p t) =
                carrierPoint (some (u.1,s)) ⟨armCarrierForward (u.1,s) v,hb⟩)),
    (`B7CylinderArms, ``arm_transition, ← `(
      ∀ {Q : LevelTree} (a : FiniteKinkPorts.Label (Kinks Q)) (k : RootPort Q)
        (τ θ α₀ : ℝ) (v : CylinderCoords), v ∈ armRoom α₀ →
        ∀ hb : armCarrierForward a v ∈ blockSrc (some a),
          carrierPoint (some a) ⟨armCarrierForward a v,hb⟩ ∈ (rimChart (collar Q k) τ θ).source →
          LocalRead (toRim (some a) k τ θ (armCarrierForward a))
            (fromRim (some a) k τ θ (armCarrierInverse a α₀)) v)),
    (`B7CylinderTie, ``localHeight_not_differentiable, ← `(
      ∀ {q : Ambient}, ‖q.1‖ = ‖q.2‖ → 0 < ‖q.1‖ →
        ¬ DifferentiableAt ℝ localHeight q)),
    (`B7CylinderCompare, ``frozen_atlas_compares_on_carrier, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3) (i : CarrierLabel Q),
        SmoothCarrierIdentification G.smoothStage (overlapAtlas Q) i ∧
          SmoothCarrierIdentification (overlapAtlas Q) G.smoothStage i)),
    (`B7CylinderSupport, ``free_end_physical, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
        (A : Band W k E) (G : GeometricTower Q 3) (τ : ℝ) (b : baseWindow A τ),
        nativePoint A G τ (b,1) ∈ physicalBoundary Q 3)),
    (`B7CylinderSupport, ``admitted_positive_window, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
        (A : Band W k E) (G : GeometricTower Q 3) (τ : ℝ),
        rimChart (collar Q k) τ 0 ∈ (overlapAtlas Q).charts.atlas ∧
        ∃ (d c : ℝ) (hc : 0 < c) (hc' : c < 1),
          0 < d ∧ d ≤ windowSize A ∧
          IsConnected (nativePoint A G τ '' interiorWindow A τ d) ∧
          IsConnected (rootMap A hc hc' G '' (overlapBlock A G τ '' interiorWindow A τ d)) ∧
          ∀ (b : baseWindow A τ) (t : unitInterval), (b,t) ∈ interiorWindow A τ d →
            0 < t.val ∧ t.val < 1 ∧
            nativePoint A G τ (b,t) ∈ (rimChart (collar Q k) τ 0).source ∧
            nativePoint A G τ (b,constTime c hc.le hc'.le t) ∈
              (rimChart (collar Q k) τ 0).source)),
    (`B7CylinderInterior, ``actual_patch_carriers, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
        (A : Band W k E) (G : GeometricTower Q 3) (pin : BlockPin G)
        (τ : ℝ) (b : baseWindow A τ) (t : unitInterval), t.val < 1 →
        ∀ {c : ℝ} (hc : 0 < c) (hc' : c < 1),
          (∃ i : CarrierLabel Q, nativePoint A G τ (b,t) ∈ (rootCarrierChart i).source) ∧
          (∃ i : CarrierLabel Q, rootMap A hc hc' G (cylinderPoint G (pointOf A τ b) t) ∈
            (rootCarrierChart i).source))),
    (`B7CylinderArmPatch, ``paired_strict_arm_reads, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
        (A : Band W k E) (G : GeometricTower Q 3) (pin : BlockPin G)
        (τ α₀ α : ℝ) (b : baseWindow A τ) (t : unitInterval), 0 < t.val → t.val < 1 →
        ∀ (u : FiniteKinkPlumbing.LocalPatches (RootSign Q)) (s : Bool),
          (pointOf A τ b).val = FiniteKinkPlumbing.localsInclusion (RootSign Q) u →
          (localCoordinates (RootSign Q u.1) u.2 : Ambient) ∈ localRim →
          (armBase u s).2 = polar N α → N < ‖(armBase u s).1‖ → |α-α₀| < Real.pi →
          ∀ {c : ℝ} (hc : 0 < c) (hc' : c < 1),
            nativePoint A G τ (b,t) ∈ (rimChart (collar Q k) τ 0).source →
            nativePoint A G τ (b,constTime c hc.le hc'.le t) ∈ (rimChart (collar Q k) τ 0).source →
            let x := cylinderPoint G (pointOf A τ b) t
            let v : CylinderCoords := ((α,(armBase u s).1),t.val)
            let f := toRim (some (u.1,s)) k τ 0 (armCarrierForward (u.1,s))
            let g := fromRim (some (u.1,s)) k τ 0 (armCarrierInverse (u.1,s) α₀)
            f v = ((rimChart (collar Q k) τ 0) (rootIn Q x)).val ∧
            f (rescale c v) = ((rimChart (collar Q k) τ 0) (rootMap A hc hc' G x)).val ∧
            LocalRead f g v ∧ LocalRead f g (rescale c v))),
    (`B7CylinderStageConsumer, ``stage_consumer, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
        (A : Band W k E) (G : GeometricTower Q 3) {c : ℝ} (hc : 0 < c) (hc' : c < 1)
        (τ : ℝ) (U : Set (RootBlock Q)) (F : E4 → E4),
        MapsTo (rootIn Q) U (rimChart (collar Q k) τ 0).source →
        MapsTo (rootMap A hc hc' G) U (rimChart (collar Q k) τ 0).source →
        (∀ x ∈ U, F ((rimChart (collar Q k) τ 0) (rootIn Q x)).val =
          ((rimChart (collar Q k) τ 0) (rootMap A hc hc' G x)).val) →
        ContDiffOn ℝ ∞ F ((fun x : RootBlock Q =>
          ((rimChart (collar Q k) τ 0) (rootIn Q x)).val) '' U) →
        letI := (overlapAtlas Q).charts
        ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (stageRootMap A G hc hc') (rootIn Q '' U))),
    (`B7CylinderSupport, ``outside_patch_consumer, ← `(
      ∀ {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
        (A : Band W k E) (G : GeometricTower Q 3) (pin : BlockPin G)
        (τ α₀ d c : ℝ) (hc : 0 < c) (hc' : c < 1),
        (∀ (b : baseWindow A τ) (t : unitInterval), (b,t) ∈ interiorWindow A τ d →
          0 < t.val ∧
          nativePoint A G τ (b,t) ∈ (rimChart (collar Q k) τ 0).source ∧
          nativePoint A G τ (b,constTime c hc.le hc'.le t) ∈ (rimChart (collar Q k) τ 0).source) →
        (∀ (b : baseWindow A τ) (t : unitInterval), (b,t) ∈ interiorWindow A τ d →
          ∃ (o : FiniteKinkPorts.Outside (Kinks Q)) (α : ℝ),
            (pointOf A τ b).val = FiniteKinkPlumbing.outsideInclusion (RootSign Q) o ∧
            (o.2 : ℂ) = polar N α ∧ |α-α₀| < Real.pi ∧
            outsideForward ((α,(o.1 : ℂ)),t.val) ∈ blockSrc (none : CarrierLabel Q) ∧
            outsideForward (rescale c ((α,(o.1 : ℂ)),t.val)) ∈ blockSrc (none : CarrierLabel Q)) →
        let read := fun x : RootBlock Q => ((rimChart (collar Q k) τ 0) (rootIn Q x)).val
        let write := fun x : RootBlock Q => ((rimChart (collar Q k) τ 0) (rootMap A hc hc' G x)).val
        let U := overlapBlock A G τ '' interiorWindow A τ d
        let F := outsideRootFormula k τ α₀ c
        (∀ x ∈ U, F (read x) = write x ∧ Injective (fderiv ℝ F (read x))) ∧
          ContDiffOn ℝ ∞ F (read '' U)))]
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

  let modules := #[`B7CylinderModel, `B7CylinderCarrier, `B7CylinderCharts, `B7CylinderTransition,
    `B7CylinderTie, `B7CylinderPatch, `B7CylinderArms, `B7CylinderCompare, `B7CylinderSupport,
    `B7CylinderInterior, `B7CylinderArmPatch, `B7CylinderStageConsumer]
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
    (`B7ScaleNative, ``pointOf_stage),
    (`B7ScaleOverlap, ``native_formula),
    (`B7ScaleOverlap, ``exists_shared_rim_support),
    (`B7ScaleAtlas, ``rim_mem_overlapAtlas),
    (`B7ScalePinned, ``pinned_cylinderPoint),
    (`CylinderPieces, ``BlockSpineConstruction.homotopy_outsideRun),
    (`CylinderPieces, ``BlockSpineConstruction.homotopy_localRun),
    (`LocalCylinder, ``BlockSpineConstruction.localCylinder_arm),
    (`ActualLocalCylinder, ``BlockSpineConstruction.localCoordinates_homotopy),
    (`SSRimCharts, ``SSRimCharts.rimChart_apply_val),
    (`SSRimRounding, ``SSRimRounding.rim_reads)]
  for (moduleName, name) in suppliers do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless visited.contains name &&
        (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing genuine supplier {name}"
    logInfo m!"SUPPLIER_PASS {moduleName} {name}"
  logInfo m!"INHERITED_RUNTIME_OVERRIDES {overrides}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={visited.size} axioms={axioms.toList}"
