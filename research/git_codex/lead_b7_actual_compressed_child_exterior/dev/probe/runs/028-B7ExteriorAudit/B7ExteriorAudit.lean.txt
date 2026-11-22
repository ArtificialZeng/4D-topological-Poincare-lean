import B7ExteriorShellEquiv
import B7ExteriorShellConnected
import B7ExteriorClampCoordinates
import Lean

/-! Exact local collar targets and kernel closure audit. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open Lean Elab Command
open Set Topology
open scoped ContinuousMap
open Poincare4D Poincare4D.B7Exterior
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree)
open Poincare4D.PlacementContractR3 (Stage)
open Poincare4D.SmoothStageLead SeamCompression B7BBranch Row4Design

run_cmd do
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × TSyntax `term) := #[
    (``branch_diff_range, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m+1)} {s : SeamIndex Q (m+1)} {h lam : ℝ}
        (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1) (hs : s.d = 0),
        branchSet Q m (seamPort s) \ range (canonical C hh hhε hp hl hs) =
          C.Γ '' {q : ℂ × ℂ | 0 ≤ q.1.im ∧ q.1.im < h ∧ scale h lam q.1.im * s.delta < ‖q.2‖ ∧ ‖q.2‖ ≤ s.delta})),
    (``isCompact_zeroRing, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m+1)} {s : SeamIndex Q (m+1)} {h lam : ℝ}
        (C : SeamCollar B s), 0 < h → h < C.ε →
        IsCompact (C.Γ '' {q : ℂ × ℂ | q.1.im = 0 ∧ lam * s.delta ≤ ‖q.2‖ ∧ ‖q.2‖ ≤ s.delta}))),
    (``shell_diff_zeroRing, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m+1)} {s : SeamIndex Q (m+1)} {h lam : ℝ}
        (C : SeamCollar B s), 0 < h → h < C.ε →
        shell C h lam \ zeroRing C lam = C.Γ '' (shellCoords s.delta h lam ∩ {q | 0 < q.1.im}))),
    (``clamp_cutoff, ← `(
      ∀ {δ h lam : ℝ}, 0 < δ → 0 < h → 0 < lam → lam < 1 →
        ∀ {q : ℂ × ℂ}, q ∈ strip δ h → q.1.im = h →
          ∀ u : unitInterval, clampCoord δ h lam (u,q) = q)),
    (``slide_preserves_normalizedRadius, ← `(
      ∀ {δ h lam : ℝ}, 0 < δ → 0 < h → 0 < lam → lam < 1 →
        ∀ {q : ℂ × ℂ}, q ∈ shellCoords δ h lam →
          ∀ u : unitInterval, normalizedRadius δ h lam (slideCoord δ h lam (u,q)) = normalizedRadius δ h lam q)),
    (``shellHomotopyEquiv, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m+1)} {s : SeamIndex Q (m+1)} {h lam : ℝ}
        (C : SeamCollar B s), 0 < h → h < C.ε → 0 < lam → lam < 1 →
          ↥(positiveShell C h lam) ≃ₕ ↥(shell C h lam))),
    (``shellHomotopyEquiv_toFun, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m+1)} {s : SeamIndex Q (m+1)} {h lam : ℝ}
        (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1),
        (shellHomotopyEquiv C hh hhε hp hl).toFun =
          ContinuousMap.inclusion (image_mono inter_subset_left : positiveShell C h lam ⊆ shell C h lam))),
    (``positiveShell_pathConnected, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m+1)} {s : SeamIndex Q (m+1)} {h lam : ℝ}
        (C : SeamCollar B s), 0 < h → h < C.ε → 0 < lam → lam < 1 → IsPathConnected (positiveShell C h lam)))]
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
  for moduleName in #[`B7ExteriorCharts, `B7ExteriorShell, `B7ExteriorClampCoordinates, `B7ExteriorShellSlide, `B7ExteriorShellEquiv, `B7ExteriorShellConnected] do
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
