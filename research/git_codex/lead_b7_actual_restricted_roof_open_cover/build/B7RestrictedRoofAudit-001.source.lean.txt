import B7RestrictedRoofPhase
import B7RestrictedRoofRelative
import B7RestrictedRoofWhiskers
import Lean

/-! Exact original interfaces and full axiom and safety audit. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open Lean Elab Command
open Set Topology
open scoped ContinuousMap
open Poincare4D Poincare4D.B7RestrictedRoof
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Poincare4D.PlacementContractR3 (Stage GeometricTower)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.Row4Design (theorem41Strong branchSet)
open Poincare4D.B7Theorem42Actual (actualPlacement childMap certifiedCollars)
open Poincare4D.B7WholeExterior (restrictedRoof positiveExterior roofInclusion)
open Poincare4D.B7Exterior (RetractionTrack)
open Poincare4D.B7RoofCover (seam torus StripSpace PatchSpace depthMotion radialMotion)
open Poincare4D.B7Parent (zeroRead)

run_cmd do
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × TSyntax `term) := #[
    (``zero_patch_outside_iff, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0) (r : ℝ) {z : ℂ}, ‖z‖ ≤ (radii h41 G pin).R a →
        (zeroRead ((coverInput G pin).collar a) (r,z) ∈
          (range (actualPlacement h41 G pin).I.into)ᶜ ↔
          (1 / 2 : ℝ) * (seam Q a).val.delta < ‖z‖))),
    (``annulus_coords, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0),
        torus Q a ∩ (range (actualPlacement h41 G pin).I.into)ᶜ =
          (fun p : ℝ × ℂ => zeroRead ((coverInput G pin).collar a) p) ''
            {p | (1 / 2 : ℝ) * (seam Q a).val.delta < ‖p.2‖ ∧ ‖p.2‖ ≤ (seam Q a).val.delta})),
    (``principal_rel_open, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G),
        IsOpen (Subtype.val ⁻¹' principalOpen h41 G pin : Set ↥(restrictedRoof h41 G pin)))),
    (``child_rel_open, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0),
        IsOpen (Subtype.val ⁻¹' childOpen h41 G pin a : Set ↥(restrictedRoof h41 G pin)))),
    (``covers, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G),
        principalOpen h41 G pin ∪ (⋃ a, childOpen h41 G pin a) =
          B7Roof.roof Q ∩ (range (actualPlacement h41 G pin).I.into)ᶜ)),
    (``exact_overlap, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0),
        principalOpen h41 G pin ∩ childOpen h41 G pin a =
          patchOpen h41 G pin a ∪ shellStrip h41 G pin a)),
    (``depth_preserves_shell, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0) (u : unitInterval) (x : StripSpace (radii h41 G pin) a),
        x.val ∈ shellStrip h41 G pin a →
        depthMotion (radii h41 G pin) a (u,x) ∈ shellStrip h41 G pin a)),
    (``depth_endpoint_outside_iff, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0) (r : ℝ) (v : B7RoofCover.Height ((radii h41 G pin).h a))
        (z : B7Parent.NormalDisk (seam Q a).val.delta),
        depthMotion (radii h41 G pin) a
          (1,B7RoofCover.stripCoordinates (radii h41 G pin) a
            ((r : DifferentialGeometry.Topology.loopCircle),v,z)) ∈
          (range (actualPlacement h41 G pin).I.into)ᶜ ↔
            (1 / 2 : ℝ) * (seam Q a).val.delta < ‖z.val‖)),
    (``shellStrip_eq_shell, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0),
        shellStrip h41 G pin a = B7Exterior.shell ((coverInput G pin).collar a)
          ((radii h41 G pin).h a) (1 / 2 : ℝ))),
    (``annularAnchor, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0), ↥(torus Q a ∩ (range (actualPlacement h41 G pin).I.into)ᶜ))),
    (``radial_preserves_exterior, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0) (u : unitInterval) (x : PatchSpace (radii h41 G pin) a),
        x.val ∈ (range (actualPlacement h41 G pin).I.into)ᶜ →
          radialMotion (radii h41 G pin) a (u,x) ∈ (range (actualPlacement h41 G pin).I.into)ᶜ)),
    (``principalRetraction, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G),
        RetractionTrack (principalOpen h41 G pin) (positiveExterior Q))),
    (``childRetraction, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0),
        RetractionTrack (childOpen h41 G pin a)
          (branchSet Q 2 a \ range (childMap h41 G pin (certifiedCollars Q) a)))),
    (``overlapRetraction, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0),
        RetractionTrack (principalOpen h41 G pin ∩ childOpen h41 G pin a)
          (torus Q a ∩ (range (actualPlacement h41 G pin).I.into)ᶜ))),
    (``relative_covers, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G),
        (Subtype.val ⁻¹' principalOpen h41 G pin) ∪
          (⋃ a, Subtype.val ⁻¹' childOpen h41 G pin a) = (univ : Set ↥(restrictedRoof h41 G pin)))),
    (``overlapRelativeEquiv, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0),
        ↥(relative h41 G pin (torus Q a ∩ (range (actualPlacement h41 G pin).I.into)ᶜ)) ≃ₕ
          ↥(relative h41 G pin (principalOpen h41 G pin ∩ childOpen h41 G pin a)))),
    (``survivingWhisker_read, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0) (t : whiskerTimes h41 G pin a),
        roofInclusion h41 G pin (survivingWhisker h41 G pin a t) = oldRoofWhisker h41 G pin a t.val ∧
          roofInclusion h41 G pin (survivingWhisker h41 G pin a t) = newRoofWhisker h41 G pin a t.val)),
    (``original_joint_excluded, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0), B7UpperAccess.joint Q a ∉ (range (actualPlacement h41 G pin).I.into)ᶜ))]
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
  for moduleName in #[`B7RestrictedRoofData, `B7RestrictedRoofTrace, `B7RestrictedRoofCover,
      `B7RestrictedRoofMotion, `B7RestrictedRoofRetractions, `B7RestrictedRoofPhase,
      `B7RestrictedRoofWhiskers, `B7RestrictedRoofRelative] do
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
