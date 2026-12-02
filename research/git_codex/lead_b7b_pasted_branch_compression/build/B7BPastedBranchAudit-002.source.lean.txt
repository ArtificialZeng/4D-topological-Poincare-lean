import B7BBranchBoundary
import Lean

/-! Exact contracts and transitive declaration audit for the whole-branch supplier. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open Lean Elab Command
open Set Topology
open scoped ContinuousMap
open Poincare4D
open Poincare4D.B7BBranch
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Poincare4D.PlacementContractR3 (Stage RootTorus rootMark physicalBoundary openSeams GeometricTower)
open Poincare4D.Row4Design
open Poincare4D.SmoothStageLead SeamCompression


run_cmd do
  let env := (← getEnv).setExporting false
  let moduleName := `B7BBranchStrip
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``seamPort, ← `(∀ {Q : LevelTree} {m : ℕ}, SeamIndex Q (m + 1) → PortIndex Q 0)),
    (``closedStripImage, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)},
        SeamCollar B s → ℝ → Set (Stage Q (m + 1)))),
    (``collarBelow, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)},
        SeamCollar B s → ℝ → Set (Stage Q (m + 1)))),
    (``strictStrip, ← `(ℝ → ℝ → Set (ℂ × ℂ))),
    (``strip_subset_seamModel, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h : ℝ} (C : SeamCollar B s), h < C.ε → strip s.delta h ⊆ seamModel s.delta C.ε)),
    (``isCompact_closedStripImage, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h : ℝ} (C : SeamCollar B s), h < C.ε → IsCompact (C.Γ '' strip s.delta h))),
    (``isOpen_collarBelow, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        (C : SeamCollar B s) (h : ℝ), IsOpen (C.Γ '' (seamModel s.delta C.ε ∩ {q | q.1.im < h})))),
    (``gamma_mem_collarBelow_iff, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        (C : SeamCollar B s) (h : ℝ) {q : ℂ × ℂ}, q ∈ seamModel s.delta C.ε →
        (C.Γ q ∈ collarBelow C h ↔ q.1.im < h))),
    (``gamma_mem_branch_iff, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        (C : SeamCollar B s), s.d = 0 → ∀ {q : ℂ × ℂ}, q ∈ seamModel s.delta C.ε →
        (C.Γ q ∈ branchSet Q m (rootPortOf Q s.d s.w) ↔ 0 ≤ q.1.im ∧ ‖q.2‖ ≤ s.delta))),
    (``closedStripImage_subset_branch, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h : ℝ} (C : SeamCollar B s), s.d = 0 → h < C.ε → C.Γ '' strip s.delta h ⊆ (branchSet Q m (seamPort s)))),
    (``branch_inter_collarBelow, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h : ℝ} (C : SeamCollar B s), s.d = 0 → h < C.ε →
        branchSet Q m (rootPortOf Q s.d s.w) ∩ (C.Γ '' (seamModel s.delta C.ε ∩ {q | q.1.im < h})) =
          C.Γ '' {q | 0 ≤ q.1.im ∧ q.1.im < h ∧ ‖q.2‖ ≤ s.delta})),
    (``branch_subset_closed_cover, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h : ℝ} (C : SeamCollar B s), s.d = 0 → h < C.ε →
        (branchSet Q m (seamPort s)) ⊆ (C.Γ '' strip s.delta h) ∪ (collarBelow C h)ᶜ))]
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

run_cmd do
  let env := (← getEnv).setExporting false
  let moduleName := `B7BPastedBranch
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``strip_overlap_cutoff, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h : ℝ} (C : SeamCollar B s), 0 < h → h < C.ε →
        (C.Γ '' strip s.delta h) ∩ (collarBelow C h)ᶜ = C.Γ '' {q | q.1.im = h ∧ ‖q.2‖ ≤ s.delta})),
    (``pasted, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s), 0 < h → h < C.ε → 0 < lam → lam < 1 → s.d = 0 →
        C((branchSet Q m (seamPort s)), (branchSet Q m (seamPort s))))),
    (``isEmbedding_pasted, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0), IsEmbedding (pasted C hh hhε hpos hlt hs))),
    (``pasted_on_strip, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0)
        (x : (branchSet Q m (seamPort s))) (hx : x.val ∈ C.Γ '' strip s.delta h),
        (pasted C hh hhε hpos hlt hs x).val = compressionMap C hh hhε hpos hlt ⟨x.val, hx⟩)),
    (``pasted_off_strip, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0) (x : (branchSet Q m (seamPort s))),
        x.val ∉ C.Γ '' strip s.delta h → pasted C hh hhε hpos hlt hs x = x)),
    (``pasted_outside, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0) (x : (branchSet Q m (seamPort s))),
        x.val ∉ collarBelow C h → pasted C hh hhε hpos hlt hs x = x)),
    (``range_pasted, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0),
        range (fun x : (branchSet Q m (seamPort s)) => (pasted C hh hhε hpos hlt hs x).val) =
          (C.Γ '' {q | 0 ≤ q.1.im ∧ q.1.im ≤ h ∧
            ‖q.2‖ ≤ (lam + (1 - lam) * q.1.im / h) * s.delta}) ∪
            ((branchSet Q m (seamPort s)) \ (C.Γ '' strip s.delta h)))),
    (``pasted_at_cutoff, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0) {q : ℂ × ℂ},
        q ∈ strip s.delta h → q.1.im = h → ∀ hx : C.Γ q ∈ (branchSet Q m (seamPort s)),
        pasted C hh hhε hpos hlt hs ⟨C.Γ q, hx⟩ = ⟨C.Γ q, hx⟩)),
    (``pasted_normal_zero, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0) {q : ℂ × ℂ},
        q ∈ strip s.delta h → q.2 = 0 → ∀ hx : C.Γ q ∈ (branchSet Q m (seamPort s)),
        pasted C hh hhε hpos hlt hs ⟨C.Γ q, hx⟩ = ⟨C.Γ q, hx⟩))]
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

run_cmd do
  let env := (← getEnv).setExporting false
  let moduleName := `B7BPastedBranch
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``pasted_below_avoids_boundary, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0) (x : (branchSet Q m (seamPort s))),
        x.val ∈ collarBelow C h → (pasted C hh hhε hpos hlt hs x).val ∉ physicalBoundary Q (m + 1))),
    (``pasted_moved_avoids_boundary, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0) (x : (branchSet Q m (seamPort s))),
        pasted C hh hhε hpos hlt hs x ≠ x → (pasted C hh hhε hpos hlt hs x).val ∉ physicalBoundary Q (m + 1))),
    (``pasted_childMark, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0) (p : FiniteKinkPorts.OuterTorus s.count),
        ∃ hx : s.childMark p ∈ (branchSet Q m (seamPort s)),
          (pasted C hh hhε hpos hlt hs ⟨s.childMark p, hx⟩).val =
            s.childMark (compressMark lam hpos hlt p) ∧
          s.childMark (compressMark lam hpos hlt p) ∉ physicalBoundary Q (m + 1))),
    (``canonical, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s), 0 < h → h < C.ε → 0 < lam → lam < 1 → s.d = 0 →
        C(Stage ((B7A.tree Q (seamPort s))) m, Stage Q (m + 1)))),
    (``isEmbedding_canonical, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0), IsEmbedding (canonical C hh hhε hpos hlt hs))),
    (``range_canonical, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0),
        range (canonical C hh hhε hpos hlt hs) =
          (C.Γ '' compressedStrip s.delta h lam) ∪ ((branchSet Q m (seamPort s)) \ (C.Γ '' strip s.delta h)))),
    (``canonical_off_strip, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0) (x : Stage ((B7A.tree Q (seamPort s))) m),
        B7A.into Q (seamPort s) m x ∉ C.Γ '' strip s.delta h →
        canonical C hh hhε hpos hlt hs x = B7A.into Q (seamPort s) m x)),
    (``canonical_outside, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0) (x : Stage ((B7A.tree Q (seamPort s))) m),
        B7A.into Q (seamPort s) m x ∉ collarBelow C h →
        canonical C hh hhε hpos hlt hs x = B7A.into Q (seamPort s) m x)),
    (``canonical_below_avoids_boundary, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0) (x : Stage ((B7A.tree Q (seamPort s))) m),
        B7A.into Q (seamPort s) m x ∈ collarBelow C h →
        canonical C hh hhε hpos hlt hs x ∉ physicalBoundary Q (m + 1))),
    (``canonical_rootMark, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0) (p : RootTorus ((B7A.tree Q (seamPort s)))),
        canonical C hh hhε hpos hlt hs (rootMark ((B7A.tree Q (seamPort s))) m p) =
          B7A.into Q (seamPort s) m (rootMark ((B7A.tree Q (seamPort s))) m (compressMark lam hpos hlt p)) ∧
        canonical C hh hhε hpos hlt hs (rootMark ((B7A.tree Q (seamPort s))) m p) ∉ physicalBoundary Q (m + 1)))]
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

run_cmd do
  let env := (← getEnv).setExporting false
  let moduleName := `B7BBranchBoundary
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``shiftSeam, ← `(
      ∀ (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ),
        SeamIndex (B7A.tree Q a) m → SeamIndex Q (m + 1))),
    (``into_childMark, ← `(
      ∀ (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ) (r : SeamIndex (B7A.tree Q a) m)
        (p : FiniteKinkPorts.OuterTorus r.count),
        B7A.into Q a m (r.childMark p) = (shiftSeam Q a m r).childMark p)),
    (``into_mapsTo_openSeams, ← `(
      ∀ (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ),
        MapsTo (B7A.into Q a m) (openSeams (B7A.tree Q a) m) (openSeams Q (m + 1)))),
    (``into_boundary_pullback, ← `(
      ∀ (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ) {x : Stage (B7A.tree Q a) m},
        B7A.into Q a m x ∈ physicalBoundary Q (m + 1) → x ∈ physicalBoundary (B7A.tree Q a) m)),
    (``canonical_boundary_pullback, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0) {x : Stage ((B7A.tree Q (seamPort s))) m},
        canonical C hh hhε hpos hlt hs x ∈ physicalBoundary Q (m + 1) →
          x ∈ physicalBoundary ((B7A.tree Q (seamPort s))) m)),
    (``compressedReembedding, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s), 0 < h → h < C.ε → 0 < lam → lam < 1 → s.d = 0 →
        ∀ {G : GeometricTower ((B7A.tree Q (seamPort s))) m} {n : ℕ} (J : Reembedding G n),
          C(Stage J.tree n, Stage Q (m + 1)))),
    (``isEmbedding_compressedReembedding, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0)
        {G : GeometricTower ((B7A.tree Q (seamPort s))) m} {n : ℕ} (J : Reembedding G n),
        IsEmbedding (compressedReembedding C hh hhε hpos hlt hs J))),
    (``compressedReembedding_rootMark, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0)
        {G : GeometricTower ((B7A.tree Q (seamPort s))) m} {n : ℕ} (J : Reembedding G n) (p : RootTorus J.tree),
        compressedReembedding C hh hhε hpos hlt hs J (rootMark J.tree n p) =
          B7A.into Q (seamPort s) m (rootMark ((B7A.tree Q (seamPort s))) m
            (compressMark lam hpos hlt (Thm51Rows34.castTorus J.into.rootKinks_eq p))))),
    (``compressedReembedding_disjoint_boundary, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        {h lam : ℝ} (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
        (hpos : 0 < lam) (hlt : lam < 1) (hs : s.d = 0)
        {G : GeometricTower ((B7A.tree Q (seamPort s))) m} {n : ℕ} (J : Reembedding G n),
        Disjoint (range (compressedReembedding C hh hhε hpos hlt hs J)) (physicalBoundary Q (m + 1))))]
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

run_cmd do
  let literals : Array (Name × TSyntax `term) := #[
    (``seamPort, ← `(fun {Q : LevelTree} {m : ℕ} (s : SeamIndex Q (m + 1)) =>
      rootPortOf Q s.d s.w)),
    (``closedStripImage, ← `(
      fun {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        (C : SeamCollar B s) (h : ℝ) => C.Γ '' strip s.delta h)),
    (``collarBelow, ← `(
      fun {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
        (C : SeamCollar B s) (h : ℝ) => C.Γ '' (seamModel s.delta C.ε ∩ {q | q.1.im < h}))),
    (``strictStrip, ← `(fun (δ h : ℝ) =>
      {q : ℂ × ℂ | 0 ≤ q.1.im ∧ q.1.im < h ∧ ‖q.2‖ ≤ δ})),
    (``shiftSeam, ← `(fun (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ)
      (r : SeamIndex (B7A.tree Q a) m) =>
      (⟨r.d + 1, Nat.succ_lt_succ r.hd, B7A.vertex Q a (r.d + 1) r.w⟩ : SeamIndex Q (m + 1))))]
  for (name, rhs) in literals do
    liftTermElabM do
      let actual := mkConst name
      let expected ← Term.elabTerm rhs (some (← Meta.inferType actual))
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      unless !expected.hasMVar && (← Meta.isDefEq actual expected) do
        throwError "Literal definition mismatch {name}"
    logInfo m!"LITERAL_DEFINITION_PASS {name}"

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let mut roots : Array Name := #[]
  for moduleName in #[`B7BBranchStrip, `B7BPastedBranch, `B7BBranchBoundary] do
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
