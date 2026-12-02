import B7ExteriorComparison
import Lean

/-! Exact original interface and radial deformation contracts. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open Lean Elab Command
open Set Topology
open scoped ContinuousMap
open Poincare4D Poincare4D.B7Exterior
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Poincare4D.PlacementContractR3 (Stage GeometricTower lowerSpine rootMark physicalBoundary)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.SmoothStageLead SeamCompression B7BBranch Row4Design

run_cmd do
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × TSyntax `term) := #[
    (``continuousOn_clampValue, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m+1)} {s : SeamIndex Q (m+1)} {h lam : ℝ}
        (C : SeamCollar B s), 0 < h → h < C.ε → 0 < lam → lam < 1 → s.d = 0 →
        ContinuousOn (clampValue C h lam) (univ ×ˢ branchSet Q m (seamPort s)))),
    (``compressed_interface_avoids_child, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m+1)} {s : SeamIndex Q (m+1)} {h lam : ℝ}
        (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1) (hs : s.d = 0)
        (D : Set ↥(Stage (B7A.tree Q (seamPort s)) m)),
        D ∩ physicalBoundary (B7A.tree Q (seamPort s)) m = range (rootMark (B7A.tree Q (seamPort s)) m) →
        ∀ {q : ℂ × ℂ}, q ∈ strip s.delta h → 0 < q.1.im → ‖q.2‖ = scale h lam q.1.im * s.delta →
        C.Γ q ∉ (canonical C hh hhε hp hl hs '' D))),
    (``cutRetraction, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m+1)} {s : SeamIndex Q (m+1)} {h lam : ℝ}
        (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1) (hs : s.d = 0)
        (D : Set ↥(Stage (B7A.tree Q (seamPort s)) m)),
        D ∩ physicalBoundary (B7A.tree Q (seamPort s)) m = range (rootMark (B7A.tree Q (seamPort s)) m) →
        RetractionTrack (cutExterior C hh hhε hp hl hs D)
          (range (canonical C hh hhε hp hl hs) \ (canonical C hh hhε hp hl hs '' D)))),
    (``coreRetraction, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m+1)} {s : SeamIndex Q (m+1)} {h lam : ℝ}
        (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1) (hs : s.d = 0)
        (N : Set ↥(Stage Q (m+1))),
        (∀ q ∈ strip s.delta h, C.Γ q ∈ N → q.2 = 0) →
        RetractionTrack (branchSet Q m (seamPort s) \ N) (range (canonical C hh hhε hp hl hs) \ N))),
    (``imageExterior_pi1, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m+1)} {s : SeamIndex Q (m+1)} {h lam : ℝ}
        (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1) (hs : s.d = 0)
        (D : Set ↥(Stage (B7A.tree Q (seamPort s)) m)),
        D ∩ physicalBoundary (B7A.tree Q (seamPort s)) m = range (rootMark (B7A.tree Q (seamPort s)) m) →
        ∀ [PathConnectedSpace (imageExterior C hh hhε hp hl hs D)],
          PathConnectedSpace (exterior C hh hhε hp hl hs D) ∧
          ∀ x : imageExterior C hh hhε hp hl hs D, Function.Bijective
            (FundamentalGroup.map (ContinuousMap.inclusion (imageExterior_subset C hh hhε hp hl hs D)) x))),
    (``theorem42_child_localNegligible, ← `(
      ∀ (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 0),
        let A := branchSet Q 2 a \ range (B7Theorem42Actual.childMap h41 G pin (B7Theorem42Actual.certifiedCollars Q) a)
        let V := branchSet Q 2 a \ B7A.into Q a 2 '' lowerSpine (theorem42Branches G pin a).tower.spines 0
        ∃ h : A ⊆ V, PathConnectedSpace A ∧
          ∀ x : A, Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion h) x)))]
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
  for moduleName in #[`B7ExteriorRadial, `B7ExteriorCover, `B7ExteriorCore, `B7ExteriorClamp,
      `B7ExteriorSelectedHeight, `B7ExteriorVanKampen, `B7ExteriorComparison] do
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
