import B7RestrictedPortPersistence
import B7RestrictedCommonPersistence
import B7RestrictedRightComparison
import Lean

/-! Exact public types and declaration provenance for the original restricted-roof persistence step. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

open Lean Elab Command
open Set Topology
open scoped ContinuousMap
open Poincare4D Poincare4D.B7RestrictedPort
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Poincare4D.PlacementContractR3 (GeometricTower Stage lowerSpine)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.Row4Design (theorem41Strong branchSet theorem42Branches)
open Poincare4D.B7RestrictedRoof (annulus annularAnchor radii)
open Poincare4D.B7WholeExterior (positiveExterior childExterior)
open Poincare4D.B7AnnularAccess (faceToOldRoof)
open DifferentialGeometry.Topology (loopCircle)
open DifferentialGeometry.Topology.VanKampen

run_cmd do
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × TSyntax `term) := #[
    (``B7RoofCover.oldOverlap_longitude_surjective, ← `(
      ∀ {Q : LevelTree} {J : B7RoofCover.Input Q} (D : B7RoofCover.Radii J)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0), a ∉ F →
        Function.Surjective (FundamentalGroup.mapOfEq (B7RoofCover.stepLongitudeSection D F a)
          (B7RoofCover.stepLongitudeSection_zero D F a)))),
    (``annularLongitudeSection, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0), C(loopCircle, ↥(annulus h41 G pin a)))),
    (``overlapLongitudeHomotopy_base, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) (u : unitInterval),
        overlapLongitudeHomotopy h41 G pin F a (u,0) = overlapSlide h41 G pin F a u)),
    (``compareOverlap_longitude, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) (v : FundamentalGroup loopCircle 0),
        let D := radii h41 G pin
        compareOverlap h41 G pin F a (FundamentalGroup.mapOfEq
          (overlapLongitudeSection h41 G pin F a) (overlapLongitudeSection_zero h41 G pin F a) v) =
          FundamentalGroup.mapOfEq (B7RoofCover.stepLongitudeSection D F a)
            (B7RoofCover.stepLongitudeSection_zero D F a) v)),
    (``compareOverlap_surjective, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0), a ∉ F →
        Function.Surjective (compareOverlap h41 G pin F a))),
    (``compareStep_bijective, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0), a ∉ F →
        Function.Bijective (compareLeft h41 G pin F a) →
        Function.Bijective (compareRight h41 G pin F a) →
        Function.Bijective (compareStep h41 G pin F a))),
    (``portPersistenceEquiv, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0), a ∉ F →
        Function.Bijective (compareLeft h41 G pin F a) →
        Function.Bijective (compareRight h41 G pin F a) →
        FundamentalGroup ↥(stepSpace h41 G pin F a) (stepAnchor h41 G pin F a) ≃*
          FundamentalGroup ↥(B7RoofCover.stepSpace (radii h41 G pin) F a)
            (B7RoofCover.stepAnchor (radii h41 G pin) F a))),
    (``portPersistenceEquiv_toMonoidHom, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) (ha : a ∉ F)
        (hleft : Function.Bijective (compareLeft h41 G pin F a))
        (hright : Function.Bijective (compareRight h41 G pin F a)),
        (portPersistenceEquiv h41 G pin F a ha hleft hright).toMonoidHom = compareStep h41 G pin F a)),
    (``toOldStep_pi1_bijective, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0), a ∉ F →
        Function.Bijective (compareLeft h41 G pin F a) →
        Function.Bijective (compareRight h41 G pin F a) →
        Function.Bijective (FundamentalGroup.map (toOldStep h41 G pin F a)
          (stepAnchor h41 G pin F a)))),
    (``toOldStep_pi1_bijective_at_root, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0), a ∉ F →
        Function.Bijective (compareLeft h41 G pin F a) →
        Function.Bijective (compareRight h41 G pin F a) →
        ∀ x : positiveExterior Q, Function.Bijective (FundamentalGroup.map (toOldStep h41 G pin F a)
          (positiveIntoStep h41 G pin F a x)))),
    (``compareStep_common_transport, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) (x : positiveExterior Q)
        (hx : faceToOldRoof Q x = commonBase h41 G pin)
        (u : FundamentalGroup ↥(stepSpace h41 G pin F a) (positiveIntoStep h41 G pin F a x)),
        let d := FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (conjugatingLoop h41 G pin F a x hx))
        FundamentalGroup.map (oldStepToRoof h41 G pin F a)
            (B7RoofCover.stepAnchor (radii h41 G pin) F a)
            (compareStep h41 G pin F a
              (FundamentalGroup.fundamentalGroupMulEquivOfPath (commonRootStepPath h41 G pin F a x) u)) =
          d * FundamentalGroup.fundamentalGroupMulEquivOfPath (commonWhiskerAt h41 G pin F a x hx)
            (FundamentalGroup.map (comparisonToRoof h41 G pin F a) (positiveIntoStep h41 G pin F a x) u) *
            d⁻¹)),
    (``compareRight_core_condition, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0),
        let B := branchSet Q 2 a
        let K := B \ B7A.into Q a 2 '' lowerSpine (theorem42Branches G pin a).tower.spines 0
        ∃ h : childExterior h41 G pin a ⊆ K,
          Function.Bijective (compareRight h41 G pin F a) ↔
          Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset : K ⊆ B))
            (Set.inclusion h (childExteriorAnchor h41 G pin a)))))]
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
  for moduleName in #[`B7OldOverlapLongitude, `B7AnnularLongitudeLift,
      `B7RestrictedPushoutPersistence, `B7RestrictedPortPersistence,
      `B7RestrictedCommonPersistence, `B7RestrictedRightComparison] do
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
      (``B7RoofCover.overlapRetraction, `B7RoofCoverRetractions),
      (``B7RoofCover.normalTorusMotion, `B7ActualChildTorusNull),
      (``B7RoofCover.projectStepTorus, `B7ActualChildTorusStep),
      (``B7RoofCover.stepLongitudeSection, `B7ActualLeftLongitudeStep),
      (``B7RoofCover.stepChildHomotopyEquiv, `B7ActualStepQuotient),
      (``B7AnnularAccess.oldRadialTrack, `B7AnnularOldRadial),
      (``B7RestrictedPort.markedIntoOverlap, `B7RestrictedPortMarked),
      (``B7RestrictedPort.overlapSlide, `B7RestrictedPortOld),
      (``B7RestrictedPort.portPushout, `B7RestrictedPortStep),
      (``B7RestrictedPort.old_portPushout, `B7RestrictedPortOld),
      (``B7RestrictedPort.compare_inter_left, `B7RestrictedPortCompare),
      (``B7RestrictedPort.compare_inter_right, `B7RestrictedPortCompare),
      (``B7RestrictedPort.compare_left_ambient, `B7RestrictedPortCompare),
      (``B7RestrictedPort.compare_right_ambient, `B7RestrictedPortCompare),
      (``B7RestrictedPort.commonWhisker_transport, `B7RestrictedPortWhisker),
      (``B7Exterior.theorem42_child_localNegligible, `B7ExteriorComparison)] do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless seen.contains name && (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing exact supplier {name} from {moduleName} in owned closure"
    logInfo m!"SUPPLIER_PASS {name} {moduleName}"
  unless allowed.all axioms.contains do
    throwError "Unexpected closure axiom set {axioms.toList}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={seen.size} axioms={axioms.toList}"
