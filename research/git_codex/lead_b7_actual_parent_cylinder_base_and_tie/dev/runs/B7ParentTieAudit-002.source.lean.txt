import B7ParentTieConsumer
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Lean Elab Command
open Set Filter Topology Function
open scoped ContDiff Manifold
open Poincare4D Poincare4D.B7ParentTie Poincare4D.B7CylinderRim
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree)
open Poincare4D.GlobalSelfPlumbing (Ambient)
open Poincare4D.InteriorHalfSpace (E4)
open Poincare4D.PlacementContractR3 (GeometricTower)
open Poincare4D.B7Thinning Poincare4D.B7RetainedScale Poincare4D.B7IdentityScale
open Poincare4D.B7AngularRepair (Rooms)
open Poincare4D.B7OuterCollar (CylinderCoords OuterRooms cylinderPoint)
open Poincare4D.BlockSpineConstruction (localCoordinates localRun)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.SSRimCharts (rimChart)
open DifferentialGeometry.Topology

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × Name × TSyntax `term) := #[
    (`B7ParentTieWinding, ``half_of_closed_track, ← `(
      ∀ (H : C(unitInterval × unitInterval,loopCircle)) (f : C(unitInterval,ℝ)),
        (∀ a, H (0,a) = (f a : loopCircle)) →
        (∀ r, H (r,1) = H (r,0)) → f 1 - f 0 = 1 →
        ∃ a : unitInterval, H (1,a) = ((1/2:ℝ) : loopCircle))),
    (`B7ParentTieCollar, ``room_radial_tie, ← `(
      ∀ {Q : LevelTree} (D : RootRooms Q) (k : RootPort Q) {r : ℝ}
        (hr : 0 ≤ r) (hle : r ≤ D.radius k),
        ∃ τ : ℝ, ∃ u : GlobalSelfPlumbing.LocalPatch (RootSign Q k),
          (point D k ((τ : loopCircle),radialDisk D k hr hle 1)).val =
            FiniteKinkPlumbing.localInclusion (RootSign Q) k u ∧
          ‖(localCoordinates (RootSign Q k) u : Ambient).1‖ =
            ‖(localCoordinates (RootSign Q k) u : Ambient).2‖)),
    (`B7ParentTieCollar, ``pointOf_center_tie, ← `(
      ∀ {Q : LevelTree} (k : RootPort Q) {J : Rooms Q} {W : OuterRooms J} {E : Extension Q k}
        (A : Band W k E),
        ∃ τ : ℝ, ∃ u : GlobalSelfPlumbing.LocalPatch (RootSign Q k),
          (pointOf A τ ⟨center k τ,center_mem A τ⟩).val =
            FiniteKinkPlumbing.localInclusion (RootSign Q) k u ∧
          ‖(localCoordinates (RootSign Q k) u : Ambient).1‖ =
            ‖(localCoordinates (RootSign Q k) u : Ambient).2‖)),
    (`B7ParentTieActual, ``actual_patch_tie, ← `(
      ∀ {Q : LevelTree} {J : Rooms Q} {W : OuterRooms J} {k : RootPort Q} {E : Extension Q k}
        (A : Band W k E) (G : GeometricTower Q 3),
        ∃ (τ d c : ℝ) (hc : 0 < c) (hc' : c < 1) (t : unitInterval),
          0 < d ∧ d ≤ windowSize A ∧ Nonempty (ActualTie A G τ d c hc hc' t))),
    (`B7ParentTieActual, ``ActualTie.exact_reads, ← `(
      ∀ {Q : LevelTree} {J : Rooms Q} {W : OuterRooms J} {k : RootPort Q} {E : Extension Q k}
        {A : Band W k E} {G : GeometricTower Q 3} {τ d c : ℝ}
        {hc : 0 < c} {hc' : c < 1} {t : unitInterval}
        (v : ActualTie A G τ d c hc hc' t), BlockPin G →
        let p := pointOf A τ (centerBase A τ)
        let u := localBase v.base
        let t' := constTime c hc.le hc'.le t
        nativePoint A G τ (centerBase A τ,t) =
          rootIn Q (FiniteKinkPlumbing.localsInclusion (RootSign Q) (localRun (RootSign Q) t u)) ∧
        rootMap A hc hc' G (cylinderPoint G p t) =
          rootIn Q (FiniteKinkPlumbing.localsInclusion (RootSign Q) (localRun (RootSign Q) t' u)) ∧
        ‖(runPoint v.base t).1‖ = t.val*N ∧ ‖(runPoint v.base t).2‖ = t.val*N ∧
        ‖(runPoint v.base t').1‖ = c*t.val*N ∧ ‖(runPoint v.base t').2‖ = c*t.val*N)),
    (`B7ParentTieOpenPatch, ``timePatch_is_patched_image, ← `(
      ∀ {Q : LevelTree} {J : Rooms Q} {W : OuterRooms J} {k : RootPort Q} {E : Extension Q k}
        (A : Band W k E) (G : GeometricTower Q 3) (τ d c : ℝ) (hc : 0 < c) (hc' : c < 1),
        rootIn Q '' timePatch A G τ d c =
          rootMap A hc hc' G '' (overlapBlock A G τ '' interiorWindow A τ d))),
    (`B7ParentTieObstruction, ``ActualTie.no_source_or_image_inverse, ← `(
      ∀ {Q : LevelTree} {J : Rooms Q} {W : OuterRooms J} {k : RootPort Q} {E : Extension Q k}
        {A : Band W k E} {G : GeometricTower Q 3} {τ d c : ℝ} {hc : 0 < c}
        {hc' : c < 1} {t : unitInterval},
        ∀ (v : ActualTie A G τ d c hc hc' t), BlockPin G → d ≤ windowSize A →
          ∀ (g₀ g₁ : Ambient → CylinderCoords),
          ReadsHeightOn (A := A) (G := G) τ d 1 g₀ →
          ReadsHeightOn (A := A) (G := G) τ d c g₁ →
          (¬ DifferentiableAt ℝ g₀ (runPoint v.base t)) ∧
          (¬ DifferentiableAt ℝ g₁ (runPoint v.base (constTime c hc.le hc'.le t))))),
    (`B7ParentTieConsumer, ``actual_rescaled_inverse_obstruction, ← `(
      ∀ {Q : LevelTree} {J : Rooms Q} {W : OuterRooms J} {k : RootPort Q} {E : Extension Q k}
        (A : Band W k E) (G : GeometricTower Q 3), BlockPin G →
        ∃ (τ d c : ℝ) (hc : 0 < c) (hc' : c < 1) (t : unitInterval)
          (_ : ActualTie A G τ d c hc hc' t),
          ∀ g : E4 → CylinderCoords,
            (∀ (b : baseWindow A τ) (s : unitInterval), (b,s) ∈ interiorWindow A τ d →
              (g ((rimChart (collar Q k) τ 0)
                (rootMap A hc hc' G (cylinderPoint G (pointOf A τ b) s))).val).2 = s.val) →
            ¬ DifferentiableAt ℝ g ((rimChart (collar Q k) τ 0)
              (rootMap A hc hc' G (cylinderPoint G (pointOf A τ (centerBase A τ)) t))).val)),
    (`B7ParentTieRounded, ``ActualTie.no_rounded_source_or_image_inverse, ← `(
      ∀ {Q : LevelTree} {k : RootPort Q} {J : Rooms Q} {W : OuterRooms J}
        {E : Extension Q k} {A : Band W k E} {G : GeometricTower Q 3}
        {τ d c : ℝ} {hc : 0 < c} {hc' : c < 1} {t : unitInterval},
        ActualTie A G τ d c hc hc' t → BlockPin G → d ≤ windowSize A →
          ∀ (g₀ g₁ : E4 → CylinderCoords),
            ReadsRoundedHeightOn (A := A) (G := G) τ d 1 g₀ →
            ReadsRoundedHeightOn (A := A) (G := G) τ d c g₁ →
            (¬ DifferentiableAt ℝ g₀ ((rimChart (collar Q k) τ 0)
              (nativePoint A G τ (centerBase A τ,t))).val) ∧
            (¬ DifferentiableAt ℝ g₁ ((rimChart (collar Q k) τ 0)
              (nativePoint A G τ (centerBase A τ,constTime c hc.le hc'.le t))).val)))]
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

  let modules := #[`B7ParentTieProjection, `B7ParentTieWinding, `B7ParentTieCollar,
    `B7ParentTieActual, `B7ParentTieOpenPatch, `B7ParentTieObstruction, `B7ParentTieRounded,
    `B7ParentTieConsumer]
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
    (`Poincare4D.FiniteTubeCoreCoordinates, ``FiniteKinkGeneratorTubes.coreCircle_first_half),
    (`Poincare4D.FiniteTubeCoreCoordinates, ``FiniteKinkGeneratorTubes.coreCircle_second_half),
    (`Mathlib.Topology.Covering.AddCircle, ``AddCircle.isCoveringMap_coe),
    (`B7ParentPatches, ``B7Parent.exists_zeroRead_mark),
    (`B7RetainedPatches, ``point_stage),
    (`B7ScaleOverlap, ``native_formula),
    (`B7ScalePinned, ``pinned_height),
    (`B7CylinderCarrier, ``local_flow),
    (`B7CylinderCarrier, ``local_tie_persists),
    (`B7CylinderTie, ``local_inverse_obstruction),
    (`B7CylinderCharts, ``carrier_rim_compat)]
  for (moduleName, name) in suppliers do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless visited.contains name &&
        (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing genuine supplier {name}"
    logInfo m!"SUPPLIER_PASS {moduleName} {name}"
  logInfo m!"INHERITED_RUNTIME_OVERRIDES {overrides}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={visited.size} axioms={axioms.toList}"
