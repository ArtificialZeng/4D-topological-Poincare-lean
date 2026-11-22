import B7RestrictedPortMarked
import B7RestrictedPortWhisker
import Lean

/-! Exact restricted and old step interfaces, supplier origins, and full proof safety. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open Lean Elab Command
open Set Topology
open scoped ContinuousMap
open Poincare4D Poincare4D.B7RestrictedPort
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Poincare4D.PlacementContractR3 (GeometricTower Stage)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.Row4Design (theorem41Strong)
open Poincare4D.B7RestrictedRoof (annulus annularAnchor radii childOpen principalOpen)
open Poincare4D.B7WholeExterior (positiveExterior)
open Poincare4D.B7AnnularAccess (faceToOldRoof oldRootWhiskerViaAnnulus)
open DifferentialGeometry.Topology.VanKampen

run_cmd do
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × TSyntax `term) := #[
    (``annulus_pathConnected, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0), IsPathConnected (annulus h41 G pin a))),
    (``step_eq_insert, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0),
        (principalOpen h41 G pin ∪ (⋃ b : ↥F, childOpen h41 G pin b.val)) ∪ childOpen h41 G pin a =
          joinedPart h41 G pin (insert a F))),
    (``stepAnchor, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0), ↥(stepSpace h41 G pin F a))),
    (``portPushout, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0), a ∉ F →
        basedGroupSquareIsPushoutStatement (stepLeft h41 G pin F a) (stepRight h41 G pin F a)
          (stepAnchor h41 G pin F a) (stepAnchor_mem h41 G pin F a))),
    (``old_portPushout, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0), a ∉ F →
        basedGroupSquareIsPushoutStatement (B7RoofCover.stepLeft (radii h41 G pin) F a)
          (B7RoofCover.stepRight (radii h41 G pin) F a)
          (B7RoofCover.stepAnchor (radii h41 G pin) F a)
          (B7RoofCover.stepAnchor_mem (radii h41 G pin) F a))),
    (``overlapSlide, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0),
        Path (toOldOverlap h41 G pin F a (overlapAnchor h41 G pin F a)) (oldOverlapAnchor h41 G pin F a))),
    (``compare_inter_left, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0),
        let D := radii h41 G pin
        (compareLeft h41 G pin F a).comp (fundamentalGroupInterToLeft (stepLeft h41 G pin F a)
          (stepRight h41 G pin F a) (stepAnchor h41 G pin F a) (stepAnchor_mem h41 G pin F a)).hom =
        (fundamentalGroupInterToLeft (B7RoofCover.stepLeft D F a) (B7RoofCover.stepRight D F a)
          (B7RoofCover.stepAnchor D F a) (B7RoofCover.stepAnchor_mem D F a)).hom.comp
          (compareOverlap h41 G pin F a))),
    (``compare_inter_right, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0),
        let D := radii h41 G pin
        (compareRight h41 G pin F a).comp (fundamentalGroupInterToRight (stepLeft h41 G pin F a)
          (stepRight h41 G pin F a) (stepAnchor h41 G pin F a) (stepAnchor_mem h41 G pin F a)).hom =
        (fundamentalGroupInterToRight (B7RoofCover.stepLeft D F a) (B7RoofCover.stepRight D F a)
          (B7RoofCover.stepAnchor D F a) (B7RoofCover.stepAnchor_mem D F a)).hom.comp
          (compareOverlap h41 G pin F a))),
    (``compare_left_ambient, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0),
        let D := radii h41 G pin
        (compareStep h41 G pin F a).comp (fundamentalGroupLeftToAmbient (stepLeft h41 G pin F a)
          (stepAnchor h41 G pin F a) (stepAnchor_mem h41 G pin F a).1).hom =
        (fundamentalGroupLeftToAmbient (B7RoofCover.stepLeft D F a)
          (B7RoofCover.stepAnchor D F a) (B7RoofCover.stepAnchor_mem D F a).1).hom.comp
          (compareLeft h41 G pin F a))),
    (``compare_right_ambient, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0),
        let D := radii h41 G pin
        (compareStep h41 G pin F a).comp (fundamentalGroupRightToAmbient (stepRight h41 G pin F a)
          (stepAnchor h41 G pin F a) (stepAnchor_mem h41 G pin F a).2).hom =
        (fundamentalGroupRightToAmbient (B7RoofCover.stepRight D F a)
          (B7RoofCover.stepAnchor D F a) (B7RoofCover.stepAnchor_mem D F a).2).hom.comp
          (compareRight h41 G pin F a))),
    (``marked_step_reads, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0)
        (p : Path (annularAnchor h41 G pin a) (annularAnchor h41 G pin a)),
        let u := FundamentalGroup.map (markedIntoStep h41 G pin F a) (annularAnchor h41 G pin a)
          (FundamentalGroup.fromPath ⟦p⟧)
        let z := FundamentalGroup.map (oldStepToRoof h41 G pin F a)
          (B7RoofCover.stepAnchor (radii h41 G pin) F a) (compareStep h41 G pin F a u)
        z = rootMarkedClass h41 G pin a p ∧ z = childMarkedClass h41 G pin a p)),
    (``commonWhisker_transport, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) (x : positiveExterior Q)
        (hx : faceToOldRoof Q x = commonBase h41 G pin)
        (u : FundamentalGroup ↥(B7Roof.roof Q) (faceToOldRoof Q x)),
        let d := FundamentalGroup.fromPath ⟦conjugatingLoop h41 G pin F a x hx⟧
        FundamentalGroup.fundamentalGroupMulEquivOfPath (oldRootWhiskerViaAnnulus h41 G pin x a) u =
          d * FundamentalGroup.fundamentalGroupMulEquivOfPath (commonWhiskerAt h41 G pin F a x hx) u * d⁻¹))]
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
  for moduleName in #[`B7RestrictedPortConnected, `B7RestrictedPortStep,
      `B7PortPathTransport, `B7RestrictedPortOld, `B7RestrictedPortCompare,
      `B7RestrictedPortMarked, `B7RestrictedPortWhisker] do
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
      (``B7RoofCover.portPushout, `B7RoofVanKampen),
      (``B7AnnularAccess.positiveExterior_pathConnected_of_port, `B7AnnularRoofComparison),
      (``B7AnnularAccess.oldRadial_at_anchor, `B7AnnularOldRadial),
      (``B7AnnularAccess.leftAnnularLoop_read, `B7AnnularLegs),
      (``B7AnnularAccess.rightAnnularLoop_read, `B7AnnularLegs),
      (``B7AnnularAccess.oldRoof_based_annular_read, `B7AnnularRoofComparison),
      (``B7RestrictedRoof.annularAnchor, `B7RestrictedRoofPhase),
      (``B7RestrictedRoof.overlapRetraction, `B7RestrictedRoofRetractions)] do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless seen.contains name && (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing exact supplier {name} from {moduleName} in owned closure"
    logInfo m!"SUPPLIER_PASS {name} {moduleName}"
  unless allowed.all axioms.contains do
    throwError "Unexpected closure axiom set {axioms.toList}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={seen.size} axioms={axioms.toList}"
