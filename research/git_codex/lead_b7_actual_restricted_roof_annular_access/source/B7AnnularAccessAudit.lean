import B7AnnularRoofComparison
import Lean

/-! Exact geometric contracts, supplier origins, and the complete owned axiom/safety gate. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open Lean Elab Command
open Set Topology
open scoped ContinuousMap
open Poincare4D Poincare4D.B7AnnularAccess
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open Poincare4D.PlacementContractR3 (Stage GeometricTower)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.Row4Design (theorem41Strong)
open Poincare4D.B7WholeExterior (negativeCorner positiveExterior childExterior)
open Poincare4D.B7RestrictedRoof
open Poincare4D.B7RoofCover (seam)
open Poincare4D.B7Theorem42Actual (actualPlacement)

run_cmd do
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × TSyntax `term) := #[
    (``cornerFree_join, ← `(
      ∀ (Q : LevelTree) {x y : Stage Q 3},
        x ∈ B7Roof.positiveFace Q \ negativeCorner Q →
          y ∈ B7Roof.positiveFace Q \ negativeCorner Q →
            JoinedIn (B7Roof.positiveFace Q \ negativeCorner Q) x y)),
    (``tube_boundary_pathConnected, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0) {r : ℝ}, 0 < r → r ≤ (seam Q a).val.delta →
        IsPathConnected (closedTube G pin a r \ openTube G pin a r))),
    (``simultaneous_endpoint_rooms, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        {x y : Stage Q 3}, x ∈ (range (actualPlacement h41 G pin).I.into)ᶜ →
        y ∈ (range (actualPlacement h41 G pin).I.into)ᶜ →
        ∃ r : PortIndex Q 0 → ℝ, ∀ a,
          (1 / 2 : ℝ) * (seam Q a).val.delta < r a ∧ r a < (seam Q a).val.delta ∧
            x ∉ closedTube G pin a (r a) ∧ y ∉ closedTube G pin a (r a))),
    (``positiveExterior_join, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        {x y : Stage Q 3}, x ∈ positiveExterior Q → y ∈ positiveExterior Q →
          JoinedIn (positiveExterior Q) x y)),
    (``positiveExterior_pathConnected_of_port, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0), IsPathConnected (positiveExterior Q))),
    (``rootAnnularPath, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (x : positiveExterior Q) (a : PortIndex Q 0), Path x (anchorFace h41 G pin a))),
    (``outsideAnnularWhisker, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (p : B7PositiveRoot.OutsideRim (Q.kinkCount 0 (rootVertex Q)))
        (hp : (outsideRoofPoint Q p).val ∈ (range (actualPlacement h41 G pin).I.into)ᶜ)
        (a : PortIndex Q 0),
        Path (ContinuousMap.inclusion (positive_subset_principal h41 G pin)
          (survivingOutsideFace h41 G pin p hp))
          (leftAnnulusLeg h41 G pin a (annularAnchor h41 G pin a)))),
    (``childAnnularWhisker, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0) (x : childExterior h41 G pin a),
        Path (ContinuousMap.inclusion (childRetraction h41 G pin a).included x)
          (rightAnnulusLeg h41 G pin a (annularAnchor h41 G pin a)))),
    (``leftLeg_retract, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0),
        (principalRetraction h41 G pin).retraction.comp (leftAnnulusLeg h41 G pin a) =
          annulusIntoFace h41 G pin a)),
    (``rightLeg_retract, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0),
        (childRetraction h41 G pin a).retraction.comp (rightAnnulusLeg h41 G pin a) =
          annulusIntoChild h41 G pin a)),
    (``oldRadial_at_anchor, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G) (h41 : theorem41Strong)
        (a : PortIndex Q 0) (u : unitInterval),
        (oldRadialTrack G pin h41 a (u,annularAnchor h41 G pin a)).val =
          B7Parent.zeroRead ((coverInput G pin).collar a)
            (0,(1-u.val) • (((3 / 4 : ℝ) * (seam Q a).val.delta : ℝ) : ℂ)))),
    (``oldSlide_endpoint_deleted, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G) (h41 : theorem41Strong)
        (a : PortIndex Q 0),
        (oldAnnularSlide G pin h41 a 1).val ∉ (range (actualPlacement h41 G pin).I.into)ᶜ)),
    (``oldRoof_legs_agree, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0),
        (faceToOldRoof Q).comp (annulusIntoFace h41 G pin a) =
          (childToOldRoof h41 G pin a).comp (annulusIntoChild h41 G pin a))),
    (``oldRootWhiskerViaAnnulus, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (x : positiveExterior Q) (a : PortIndex Q 0),
        Path (faceToOldRoof Q x) (oldJointRoof G pin h41 a)))]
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
  for moduleName in #[`B7AnnularPathDetour, `B7AnnularCornerFree, `B7AnnularRooms,
      `B7AnnularRootPaths, `B7AnnularLegs, `B7AnnularOldRadial, `B7AnnularRoofComparison] do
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
  for (name, moduleName) in #[
      (``B7PositiveRoot.outsideRim_pathConnected, `B7OutsideMarkedPaths),
      (``B7PositiveRoot.positiveBoundaryAdjunction, `B7PositiveBoundaryAdjunction),
      (``B7PositiveRoot.positiveBoundaryIntoRoof, `B7RoofPositiveFaceAdjunction),
      (``annularAnchor, `B7RestrictedRoofPhase),
      (``principalRetraction, `B7RestrictedRoofRetractions),
      (``childRetraction, `B7RestrictedRoofRetractions),
      (``overlapRetraction, `B7RestrictedRoofRetractions),
      (``B7Exterior.theorem42_child_localNegligible, `B7ExteriorComparison)] do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless seen.contains name && (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing exact supplier {name} from {moduleName} in owned closure"
    logInfo m!"SUPPLIER_PASS {name} {moduleName}"
  unless allowed.all axioms.contains do
    throwError "Unexpected closure axiom set {axioms.toList}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={seen.size} axioms={axioms.toList}"
