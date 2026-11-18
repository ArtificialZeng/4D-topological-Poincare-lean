import B7ArbitraryRootMeridian
import Lean

/-! Ownership, dependency safety, and source origins for the arbitrary finite signed detector on the original child. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

open Lean Elab Command
open Set Topology
open scoped ContinuousMap
open Poincare4D Poincare4D.B7ArbitraryDetector
open Poincare4D.B7ChildOutgoing (rootExterior markedCircleAtRoot winding)
open Poincare4D.B7ChildRootCore (markedMeridianClass)
open Poincare4D.PreferredFramingTraceObligation
  (PortRim LocalBoundary OutsideExterior localPortRim outsideToExterior meridianMap)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open Poincare4D.PlacementContractR3 (GeometricTower)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.Row4Design (theorem41Strong)
open DifferentialGeometry.Topology (loopCircle)
open Poincare4D.GlobalSelfPlumbing (Plane)

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let mut roots : Array Name := #[]
  for moduleName in #[`B7ArbitraryDetectorRim, `B7ArbitraryDetectorBoundary,
      `B7ArbitraryRootMeridian] do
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
    logInfo m!"OWNED_PASS {name} private={isPrivateName name}"

  -- Every owned constant is a root of this traversal, so the axiom and
  -- safety checks apply to each owned constant as well as their union.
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
      (``PreferredFramingTraceObligation.actual_detector_port_compatibility,
        `ActualDetectorPortCompatibilityProof),
      (``PreferredFramingTraceObligation.bridgePerturbation_norm_le, `ActualLocalDetector),
      (``B7ChildOutgoing.readRawBoundary, `B7OneKinkWinding),
      (``ActualStageNegativeCornerProof.block_rim_iff, `StageNegativeCorner),
      (``ActualLowSpinePi1Proof.rayHomeo_one, `LowSpineCollar),
      (``B7ChildOutgoing.markedMeridian_detected_by_root_winding, `B7NormalizeChildWinding),
      (``B7ChildOutgoing.normalized_outgoing_zero, `B7NormalizeChildWinding),
      (``B7ChildOutgoing.compareRight_obstructed_by_winding, `B7MarkedWindingCriterion),
      (``B7ChildRootCore.markedBase_is_anchor, `B7ChildMarkedMeridian),
      (``B7RestrictedPort.compareRight_core_condition, `B7RestrictedRightComparison)] do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless seen.contains name && (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing exact supplier {name} from {moduleName} in owned closure"
    logInfo m!"SUPPLIER_PASS {name} {moduleName}"
  unless allowed.all axioms.contains do
    throwError "Unexpected closure axiom set {axioms.toList}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={seen.size} axioms={axioms.toList}"

run_cmd do
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × TSyntax `term) := #[
    (``bridgeBase_real_bounds, ← `(
      ∀ {n : ℕ} (s : Fin n → Bool) (k : Fin n) (q : LocalBoundary (s k)),
        4 * (k : ℝ) - 5/4 ≤ (bridgeBase s k q).re ∧
          (bridgeBase s k q).re ≤ 4 * (k : ℝ) + 5/4)),
    (``bridgeBase_rim, ← `(
      ∀ {n : ℕ} (s : Fin n → Bool) (k : Fin n) (b : Bool) (p : PortRim),
        bridgeBase s k (localPortRim (s k) b p) = ((outsideRim s k b p).val.1 : Plane))),
    (``full_rim, ← `(
      ∀ {n : ℕ} (s : Fin n → Bool) (k : Fin n) (b : Bool) (p : PortRim),
        localMap s k (localPortRim (s k) b p) = outsideMap s (outsideRim s k b p))),
    (``maps_on_actual_overlap, ← `(
      ∀ {n : ℕ} (s : Fin n → Bool) (k : Fin n) (q : LocalBoundary (s k))
        (p : OutsideExterior s),
        FiniteKinkPlumbing.localInclusion s k q.val = FiniteKinkPlumbing.outsideInclusion s p.val →
          localMap s k q = outsideMap s p)),
    (``detector_outside, ← `(
      ∀ {n : ℕ} (s : Fin n → Bool) (p : OutsideExterior s),
        detector s (outsideToExterior s p) = outsideMap s p)),
    (``detector_local, ← `(
      ∀ {n : ℕ} (s : Fin n → Bool) (k : Fin n) (q : LocalBoundary (s k)),
        detector s (localToRaw s k q) = localMap s k q)),
    (``angleDetector_meridian, ← `(
      ∀ {n : ℕ} (s : Fin n → Bool) (θ : loopCircle),
        angleDetector s (meridianMap s θ) = θ)),
    (``rootDetector_winding, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0),
        winding ((rootDetector a).comp (markedCircleAtRoot a)) = 1)),
    (``rootCandidate_of_multipleKinks, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0),
        1 < (B7A.tree Q a).kinkCount 0 (rootVertex (B7A.tree Q a)) →
          ∃ f : C(↥(rootExterior (B7A.tree Q a)),loopCircle),
            winding (f.comp (markedCircleAtRoot a)) = 1)),
    (``markedMeridian_nontrivial, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0) (G : GeometricTower Q 3) (pin : BlockPin G),
        markedMeridianClass G pin a ≠ 1)),
    (``compareRight_not_bijective, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0) (G : GeometricTower Q 3) (pin : BlockPin G)
        (h41 : theorem41Strong) (L : Set (PortIndex Q 0)),
        ¬ Function.Bijective (B7RestrictedPort.compareRight h41 G pin L a)))]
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
