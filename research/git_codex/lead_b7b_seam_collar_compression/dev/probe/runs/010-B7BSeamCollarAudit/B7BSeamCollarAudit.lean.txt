import B7BSeamCollarCompression
import Lean

/-! Independent type contracts and declaration-closure checks for the compression supplier. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Lean Elab Command
open Set Topology
open Poincare4D
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree)
open Poincare4D.GlobalSelfPlumbing (normalRadius)
open Poincare4D.PlacementContractR3 (Stage physicalBoundary)
open Poincare4D.SmoothStageLead
open Poincare4D.SmoothStageLead.SeamCompression
open DifferentialGeometry.Topology (loopCircle)

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let moduleName := `B7BSeamCollarCompression
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``scale, ← `(ℝ → ℝ → ℝ → ℝ)),
    (``strip, ← `(ℝ → ℝ → Set (ℂ × ℂ))),
    (``compressedStrip, ← `(ℝ → ℝ → ℝ → Set (ℂ × ℂ))),
    (``compressCoord, ← `(ℝ → ℝ → (ℂ × ℂ) → ℂ × ℂ)),
    (``scale_bounds, ← `(
      ∀ {h lam : ℝ}, 0 < h → 0 < lam → lam < 1 →
        ∀ {t : ℝ}, 0 ≤ t → t ≤ h → 0 < scale h lam t ∧ scale h lam t ≤ 1)),
    (``compressCoord_mem_model, ← `(
      ∀ {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m} {h lam : ℝ}
        (C : SeamCollar B s), 0 < h → h < C.ε → 0 < lam → lam < 1 →
        ∀ {q : ℂ × ℂ}, q ∈ strip s.delta h → compressCoord h lam q ∈ seamModel s.delta C.ε)),
    (``compressCoord_fst, ← `(
      ∀ (h lam : ℝ) (q : ℂ × ℂ), (compressCoord h lam q).1 = q.1)),
    (``compressCoord_normal_zero, ← `(
      ∀ (h lam : ℝ) {q : ℂ × ℂ}, q.2 = 0 → compressCoord h lam q = q)),
    (``compressCoord_at_cutoff, ← `(
      ∀ {h lam : ℝ}, 0 < h → ∀ {q : ℂ × ℂ}, q.1.im = h → compressCoord h lam q = q)),
    (``compressCoord_at_seam_lt, ← `(
      ∀ {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m} {h lam : ℝ}
        (C : SeamCollar B s), 0 < lam → lam < 1 →
        ∀ {q : ℂ × ℂ}, q.1.im = 0 → ‖q.2‖ ≤ s.delta → ‖(compressCoord h lam q).2‖ < s.delta)),
    (``depthZero_read, ← `(
      ∀ {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m} {lam : ℝ}
        (C : SeamCollar B s) (h : ℝ), 0 < lam → lam < 1 →
        ∀ {q : ℂ × ℂ}, q.1.im = 0 → ‖q.2‖ ≤ s.delta →
        ∃ a b : FiniteKinkPorts.OuterTorus s.count,
          a.1 = (FiniteOuterCoordinates.circleCoordinate s.count).symm (q.1.re : loopCircle) ∧
          (a.2 : ℂ) = (normalRadius / s.delta) • q.2 ∧
          b.1 = a.1 ∧ (b.2 : ℂ) = lam • (a.2 : ℂ) ∧
          C.Γ q = s.childMark a ∧ C.Γ (compressCoord h lam q) = s.childMark b ∧
          C.Γ (compressCoord h lam q) ∉ physicalBoundary T m)),
    (``compression, ← `(
      ∀ {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m} {h lam : ℝ}
        (C : SeamCollar B s), 0 < h → h < C.ε → 0 < lam → lam < 1 →
        (C.Γ '' strip s.delta h : Set (Stage T m)) ≃ₜ
          (C.Γ '' compressedStrip s.delta h lam : Set (Stage T m)))),
    (``compressionMap, ← `(
      ∀ {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m} {h lam : ℝ}
        (C : SeamCollar B s), 0 < h → h < C.ε → 0 < lam → lam < 1 →
        (C.Γ '' strip s.delta h : Set (Stage T m)) → Stage T m)),
    (``compressionMap_apply, ← `(
      ∀ {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m} {h lam : ℝ}
        (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hlam_pos : 0 < lam) (hlam_lt : lam < 1) {q : ℂ × ℂ} (hq : q ∈ strip s.delta h),
        compressionMap C hh hhε hlam_pos hlam_lt ⟨C.Γ q, q, hq, rfl⟩ =
          C.Γ (q.1, (lam + (1 - lam) * q.1.im / h) • q.2))),
    (``compression_symm_apply, ← `(
      ∀ {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m} {h lam : ℝ}
        (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hlam_pos : 0 < lam) (hlam_lt : lam < 1) {q : ℂ × ℂ}
        (hq : q ∈ compressedStrip s.delta h lam),
        ((compression C hh hhε hlam_pos hlam_lt).symm ⟨C.Γ q, q, hq, rfl⟩ : Stage T m) =
          C.Γ (q.1, (lam + (1 - lam) * q.1.im / h)⁻¹ • q.2))),
    (``isEmbedding_compressionMap, ← `(
      ∀ {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m} {h lam : ℝ}
        (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hlam_pos : 0 < lam) (hlam_lt : lam < 1),
        IsEmbedding (compressionMap C hh hhε hlam_pos hlam_lt))),
    (``range_compressionMap, ← `(
      ∀ {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m} {h lam : ℝ}
        (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hlam_pos : 0 < lam) (hlam_lt : lam < 1),
        range (compressionMap C hh hhε hlam_pos hlam_lt) =
          C.Γ '' {q | 0 ≤ q.1.im ∧ q.1.im ≤ h ∧ ‖q.2‖ ≤
            (lam + (1 - lam) * q.1.im / h) * s.delta})),
    (``compressionMap_at_cutoff, ← `(
      ∀ {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m} {h lam : ℝ}
        (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hlam_pos : 0 < lam) (hlam_lt : lam < 1) {q : ℂ × ℂ}
        (hq : q ∈ strip s.delta h), q.1.im = h →
        compressionMap C hh hhε hlam_pos hlam_lt ⟨C.Γ q, q, hq, rfl⟩ = C.Γ q)),
    (``compressionMap_normal_zero, ← `(
      ∀ {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m} {h lam : ℝ}
        (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hlam_pos : 0 < lam) (hlam_lt : lam < 1) {q : ℂ × ℂ}
        (hq : q ∈ strip s.delta h), q.2 = 0 →
        compressionMap C hh hhε hlam_pos hlam_lt ⟨C.Γ q, q, hq, rfl⟩ = C.Γ q)),
    (``compressMark, ← `(
      ∀ {n : ℕ} (lam : ℝ), 0 < lam → lam < 1 →
        FiniteKinkPorts.OuterTorus n → FiniteKinkPorts.OuterTorus n)),
    (``compressionMap_childMark, ← `(
      ∀ {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m} {h lam : ℝ}
        (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hlam_pos : 0 < lam) (hlam_lt : lam < 1) (a : FiniteKinkPorts.OuterTorus s.count),
        let b := compressMark lam hlam_pos hlam_lt a
        ∃ ha : s.childMark a ∈ C.Γ '' strip s.delta h,
          compressionMap C hh hhε hlam_pos hlam_lt ⟨s.childMark a, ha⟩ = s.childMark b ∧
          ‖(b.2 : ℂ)‖ < normalRadius ∧ s.childMark b ∉ physicalBoundary T m))]
  let binderInfos := fun (type : Expr) => Id.run do
    let mut type := type
    let mut infos : Array BinderInfo := #[]
    while let .forallE _ _ body info := type.consumeMData do
      infos := infos.push info
      type := body
    return infos
  for (name, syntaxType) in contracts do
    unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {name}"
    let some info := env.find? name | throwError "Missing declaration {name}"
    let expected ← liftTermElabM do
      let type ← Term.elabType syntaxType
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    unless info.levelParams.isEmpty && !expected.hasMVar &&
        binderInfos info.type == binderInfos expected &&
        (← liftTermElabM <| Meta.isDefEq info.type expected) do
      throwError "Exact type mismatch for {name}:\nactual: {info.type}\nexpected: {expected}"
    logInfo m!"EXACT_TYPE_PASS {name}"

  let coordinateDefinitions : Array (Name × TSyntax `term) := #[
    (``scale, ← `(fun (h lam t : ℝ) => lam + (1 - lam) * t / h)),
    (``strip, ← `(fun (δ h : ℝ) =>
      {q : ℂ × ℂ | 0 ≤ q.1.im ∧ q.1.im ≤ h ∧ ‖q.2‖ ≤ δ})),
    (``compressedStrip, ← `(fun (δ h lam : ℝ) =>
      {q : ℂ × ℂ | 0 ≤ q.1.im ∧ q.1.im ≤ h ∧
        ‖q.2‖ ≤ (lam + (1 - lam) * q.1.im / h) * δ})),
    (``compressCoord, ← `(fun (h lam : ℝ) (q : ℂ × ℂ) =>
      (q.1, (lam + (1 - lam) * q.1.im / h) • q.2)))]
  for (name, rhs) in coordinateDefinitions do
    liftTermElabM do
      let actual := mkConst name
      let expected ← Term.elabTerm rhs (some (← Meta.inferType actual))
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      unless !expected.hasMVar && (← Meta.isDefEq actual expected) do
        throwError "Literal definition mismatch {name}"
    logInfo m!"LITERAL_DEFINITION_PASS {name}"
  liftTermElabM do
    let prop ← Term.elabType (← `(
      ∀ {n : ℕ} (lam : ℝ) (hpos : 0 < lam) (hlt : lam < 1)
        (a : FiniteKinkPorts.OuterTorus n),
        let b := compressMark lam hpos hlt a
        b.1 = a.1 ∧ (b.2 : ℂ) = lam • (a.2 : ℂ)))
    let proof ← Term.elabTerm (← `(fun _ _ _ _ => ⟨rfl, rfl⟩)) (some prop)
    Term.synthesizeSyntheticMVarsNoPostponing
    if (← instantiateMVars proof).hasMVar then
      throwError "Unresolved literal mark proof"
  logInfo "LITERAL_MARK_COORDINATES_PASS"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {moduleName}"
  let roots := data.constNames
  unless roots.size ≥ contracts.size do
    throwError "Missing owned declarations"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in roots do
    unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected owned origin {name}"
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
