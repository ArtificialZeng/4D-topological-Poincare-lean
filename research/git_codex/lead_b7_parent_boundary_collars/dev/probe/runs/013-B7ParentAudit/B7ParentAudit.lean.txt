import B7ParentIsotopy
import Lean

/-! Exact contracts and full owned declaration-closure checks. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open Lean Elab Command
open Set Metric Topology
open scoped ContinuousMap
open Poincare4D Poincare4D.B7Parent
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree)
open Poincare4D.PlacementContractR3 (Stage blockIn rootMark)
open Poincare4D.SmoothStageLead SeamCompression
open DifferentialGeometry.Topology (loopCircle)
open Poincare4D.GlobalSelfPlumbing (normalRadius)

run_cmd do
  let env := (← getEnv).setExporting false
  let moduleName := `B7ParentBoundary
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``parentIn, ← `(
      ∀ {Q : LevelTree} {m : ℕ} (s : SeamIndex Q m), C(ParentBlock s,Stage Q m))),
    (``boundaryIn, ← `(
      ∀ {Q : LevelTree} {m : ℕ} (s : SeamIndex Q m), C(ParentBoundary s,Stage Q m))),
    (``isEmbedding_parentIn, ← `(
      ∀ {Q : LevelTree} {m : ℕ} (s : SeamIndex Q m), IsEmbedding (parentIn s))),
    (``isEmbedding_boundaryIn, ← `(
      ∀ {Q : LevelTree} {m : ℕ} (s : SeamIndex Q m), IsEmbedding (boundaryIn s))),
    (``parentLift, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s), ↑(seamModel s.delta C.ε ∩ {q | q.1.im ≤ 0}) → ParentBlock s)),
    (``parentIn_parentLift, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s) (q : ↑(seamModel s.delta C.ε ∩ {q | q.1.im ≤ 0})),
      parentIn s (parentLift C q) = C.Γ q.val)),
    (``continuous_parentLift, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s), Continuous (parentLift C))),
    (``attach_strict_positive, ← `(
      ∀ {Q : LevelTree} {m : ℕ} (s : SeamIndex Q m) (a : FiniteKinkPorts.OuterTorus s.count),
      attach s a ∈ PlacementContract.positiveFace (Q.sign s.d s.parent) \ PlacementContract.negativeFace (Q.sign s.d s.parent)))]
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
  let moduleName := `B7ParentBoundary
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``gamma_mem_parent_iff, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s), ∀ {q : ℂ × ℂ}, q ∈ seamModel s.delta C.ε →
      (C.Γ q ∈ range (parentIn s) ↔ q.1.im ≤ 0))),
    (``parentLift_mark, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s) (q : ↑(seamModel s.delta C.ε ∩ {q | q.1.im ≤ 0})),
      q.val.1.im = 0 → ‖q.val.2‖ ≤ s.delta →
      ∃ a : FiniteKinkPorts.OuterTorus s.count,
        a.1 = (FiniteOuterCoordinates.circleCoordinate s.count).symm (q.val.1.re : loopCircle) ∧
        (a.2 : ℂ) = (normalRadius / s.delta) • q.val.2 ∧ parentLift C q = attach s a)),
    (``gamma_mem_parentBoundary_iff, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s), ∀ {q : ℂ × ℂ}, q ∈ seamModel s.delta C.ε →
      (C.Γ q ∈ range (boundaryIn s) ↔ q.1.im = 0))),
    (``parentLift_boundary_iff, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s) (q : ↑(seamModel s.delta C.ε ∩ {q | q.1.im ≤ 0})),
      (parentLift C q ∈ ParentBoundary s ↔ q.val.1.im = 0))),
    (``phaseWindow_parentBoundary, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s) (t : ℝ),
      range (boundaryIn s) ∩ (C.Γ '' (seamModel s.delta C.ε ∩ phaseWindow t)) =
        C.Γ '' (seamModel s.delta C.ε ∩ phaseWindow t ∩ {q | q.1.im = 0})))]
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
  let moduleName := `B7ParentPatches
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``closedImage_eq_fundamental, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s) (r : ℝ), r < s.delta + C.ε →
      closedImage C r = (fun p : ℝ × ℂ => C.Γ ((p.1 : ℂ), p.2)) ''
        (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) r))),
    (``isCompact_closedImage, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} {r : ℝ} (C : SeamCollar B s), r < s.delta + C.ε → IsCompact (closedImage C r))),
    (``isCompact_closedPatch, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} {r : ℝ} (C : SeamCollar B s), r < s.delta + C.ε → IsCompact (closedPatch C r))),
    (``isOpen_openPatch, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} {r : ℝ} (C : SeamCollar B s), r ≤ s.delta + C.ε → IsOpen (openPatch C r))),
    (``closedImage_delta, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s), closedImage C s.delta = closedSeam Q m s)),
    (``negativeImage_eq_rootMark, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {s : SeamIndex Q m}, s.d = 0 → negativeImage s = range (rootMark Q m))),
    (``exists_expanded_in_open, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s) {U : Set (Stage Q m)},
      IsOpen U → closedSeam Q m s ⊆ U →
      ∃ η : ℝ, 0 < η ∧ η < C.ε ∧ closedImage C (s.delta + η) ⊆ U)),
    (``exists_expanded_parentPatch, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s),
      ∃ η : ℝ, 0 < η ∧ η < C.ε ∧
        IsCompact (closedPatch C (s.delta + η)) ∧ IsOpen (openPatch C (s.delta + η)) ∧
        closedPatch C s.delta ⊆ openPatch C (s.delta + η) ∧
        ∀ x ∈ closedPatch C (s.delta + η),
          (x : ParentBlock s) ∈ PlacementContract.positiveFace (Q.sign s.d s.parent) \
            PlacementContract.negativeFace (Q.sign s.d s.parent)))]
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
  let moduleName := `B7ParentPatches
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``exists_simultaneous_expanded_parentPatches, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m}
        (C : ∀ i : {s : SeamIndex Q m // s.d = 0}, SeamCollar B i.val),
      ∃ η : {s : SeamIndex Q m // s.d = 0} → ℝ,
        (∀ i, 0 < η i ∧ η i < (C i).ε ∧
          Disjoint (closedImage (C i) (i.val.delta + η i)) (range (rootMark Q m)) ∧
          IsCompact (closedPatch (C i) (i.val.delta + η i)) ∧
          IsOpen (openPatch (C i) (i.val.delta + η i)) ∧
          closedPatch (C i) i.val.delta ⊆ openPatch (C i) (i.val.delta + η i)) ∧
        Pairwise (fun i j : {s : SeamIndex Q m // s.d = 0} =>
          Disjoint (closedImage (C i) (i.val.delta + η i)) (closedImage (C j) (j.val.delta + η j)))))]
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
  let moduleName := `B7ParentPatchCoordinates
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``patchCoordinates, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} {r : ℝ} (C : SeamCollar B s), r < s.delta + C.ε → (loopCircle × NormalDisk r) ≃ₜ closedPatch C r)),
    (``boundaryIn_patchCoordinates, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} {r : ℝ} (C : SeamCollar B s) (hr : r < s.delta + C.ε) (t : ℝ) (z : NormalDisk r),
      boundaryIn s (patchCoordinates C hr ((t : loopCircle), z)).val = C.Γ ((t : ℂ), z.val))),
    (``patchCoordinates_mem_open, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} {r : ℝ} (C : SeamCollar B s) (hr : r < s.delta + C.ε) (p : loopCircle × NormalDisk r),
      ((patchCoordinates C hr p).val ∈ openPatch C r ↔ ‖p.2.val‖ < r)))]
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
  let moduleName := `B7ParentIsotopy
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``radialNormal_inner, ← `(
      ∀ {δ R L : ℝ} {z : ℂ}, ‖z‖ ≤ δ → radialNormal δ R L z = L • z)),
    (``strictMono_radialRadius, ← `(
      ∀ {δ R L : ℝ}, 0 < δ → δ < R → 0 < L → L ≤ 1 → StrictMono (radialRadius δ R L))),
    (``radialRadius_outer, ← `(
      ∀ {δ R L : ℝ}, δ < R → radialRadius δ R L R = R)),
    (``radialIsotopy, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} {R lam : ℝ}
      (C : SeamCollar B s) (hR : s.delta < R) (hr : R < s.delta + C.ε)
      (hpos : 0 < lam) (hlt : lam < 1), (unitInterval × ParentBoundary s) ≃ₜ (unitInterval × ParentBoundary s))),
    (``radialIsotopy_time, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} {R lam : ℝ}
      (C : SeamCollar B s) (hR : s.delta < R) (hr : R < s.delta + C.ε)
      (hpos : 0 < lam) (hlt : lam < 1) (p : unitInterval × ParentBoundary s),
      (radialIsotopy C hR hr hpos hlt p).1 = p.1)),
    (``radialIsotopy_coordinates, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} {R lam : ℝ}
      (C : SeamCollar B s) (hR : s.delta < R) (hr : R < s.delta + C.ε)
      (hpos : 0 < lam) (hlt : lam < 1) (u : unitInterval) (q : loopCircle × NormalDisk R),
      (radialIsotopy C hR hr hpos hlt (u, (patchCoordinates C hr q).val)).2 =
        (patchCoordinates C hr (q.1, radialDiskAt (lt_trans C.ε_pos C.ε_lt) hR hpos hlt (u, q.2))).val)),
    (``radialIsotopy_outside, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} {R lam : ℝ}
      (C : SeamCollar B s) (hR : s.delta < R) (hr : R < s.delta + C.ε)
      (hpos : 0 < lam) (hlt : lam < 1) (u : unitInterval) (x : ParentBoundary s),
      x ∉ openPatch C R → (radialIsotopy C hR hr hpos hlt (u, x)).2 = x)),
    (``radialIsotopy_at_zero, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} {R lam : ℝ}
      (C : SeamCollar B s) (hR : s.delta < R) (hr : R < s.delta + C.ε)
      (hpos : 0 < lam) (hlt : lam < 1) (x : ParentBoundary s),
      radialIsotopy C hR hr hpos hlt (0, x) = (0, x)))]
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
  let moduleName := `B7ParentIsotopy
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``radialIsotopy_normal_zero, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} {R lam : ℝ}
      (C : SeamCollar B s) (hR : s.delta < R) (hr : R < s.delta + C.ε)
      (hpos : 0 < lam) (hlt : lam < 1) (u : unitInterval) (θ : loopCircle),
      let z : NormalDisk R := ⟨0, mem_closedBall_self (lt_trans (lt_trans C.ε_pos C.ε_lt) hR).le⟩
      radialIsotopy C hR hr hpos hlt (u, (patchCoordinates C hr (θ, z)).val) =
        (u, (patchCoordinates C hr (θ, z)).val))),
    (``radialIsotopy_outer, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} {R lam : ℝ}
      (C : SeamCollar B s) (hR : s.delta < R) (hr : R < s.delta + C.ε)
      (hpos : 0 < lam) (hlt : lam < 1) (u : unitInterval) (θ : loopCircle) (z : NormalDisk R),
      ‖z.val‖ = R → radialIsotopy C hR hr hpos hlt (u, (patchCoordinates C hr (θ, z)).val) =
        (u, (patchCoordinates C hr (θ, z)).val))),
    (``radialIsotopy_negative, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} {R lam : ℝ}
      (C : SeamCollar B s) (hR : s.delta < R) (hr : R < s.delta + C.ε)
      (hpos : 0 < lam) (hlt : lam < 1) (u : unitInterval) (x : ParentBoundary s),
      x.val ∈ PlacementContract.negativeFace (Q.sign s.d s.parent) →
      (∀ b ∈ closedPatch C R, b.val ∉ PlacementContract.negativeFace (Q.sign s.d s.parent)) →
      radialIsotopy C hR hr hpos hlt (u, x) = (u, x))),
    (``radialIsotopy_mark, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} {R lam : ℝ}
      (C : SeamCollar B s) (hR : s.delta < R) (hr : R < s.delta + C.ε)
      (hpos : 0 < lam) (hlt : lam < 1) (a : FiniteKinkPorts.OuterTorus s.count),
      (radialIsotopy C hR hr hpos hlt (1, ⟨attach s a, attach_mem_boundary s a⟩)).2.val =
        attach s (compressMark lam hpos hlt a)))]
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
  let moduleName := `B7ParentBoundary
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``ParentBlock, ← `(
      ∀ {Q : LevelTree} {m : ℕ} (s : SeamIndex Q m), Type)),
    (``ParentBoundary, ← `(
      ∀ {Q : LevelTree} {m : ℕ} (s : SeamIndex Q m), Set (ParentBlock s))),
    (``attach, ← `(
      ∀ {Q : LevelTree} {m : ℕ} (s : SeamIndex Q m) (a : FiniteKinkPorts.OuterTorus s.count), ParentBlock s)),
    (``attach_mem_boundary, ← `(
      ∀ {Q : LevelTree} {m : ℕ} (s : SeamIndex Q m) (a : FiniteKinkPorts.OuterTorus s.count), attach s a ∈ ParentBoundary s)),
    (``parentIn_attach, ← `(
      ∀ {Q : LevelTree} {m : ℕ} (s : SeamIndex Q m) (a : FiniteKinkPorts.OuterTorus s.count), parentIn s (attach s a) = s.childMark a)),
    (``continuousOn_gamma, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s), ContinuousOn C.Γ (seamModel s.delta C.ε)))]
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
  let moduleName := `B7ParentPatches
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``zeroRead, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s), (ℝ × ℂ) → Stage Q m)),
    (``closedImage, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s), ℝ → Set (Stage Q m))),
    (``openImage, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s), ℝ → Set (Stage Q m))),
    (``closedPatch, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s), ℝ → Set (ParentBoundary s))),
    (``openPatch, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s), ℝ → Set (ParentBoundary s))),
    (``zeroCoord_mem_model, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s) {t : ℝ} {z : ℂ}, ‖z‖ < s.delta + C.ε → ((t : ℂ),z) ∈ seamModel s.delta C.ε)),
    (``continuousOn_zeroRead, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s), ContinuousOn (zeroRead C) {p | ‖p.2‖ < s.delta + C.ε})),
    (``zeroRead_periodic, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s) {z : ℂ}, ‖z‖ < s.delta + C.ε → Function.Periodic (fun t : ℝ => zeroRead C (t,z)) 1))]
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
  let moduleName := `B7ParentPatches
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``closedImage_subset_boundary, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} {r : ℝ} (C : SeamCollar B s), r < s.delta + C.ε → closedImage C r ⊆ range (boundaryIn s))),
    (``image_closedPatch, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} {r : ℝ} (C : SeamCollar B s), r < s.delta + C.ε → boundaryIn s '' closedPatch C r = closedImage C r)),
    (``exists_zeroRead_mark, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m} (C : SeamCollar B s) (a : FiniteKinkPorts.OuterTorus s.count),
        ∃ t : ℝ, (t : loopCircle) = FiniteOuterCoordinates.circleCoordinate s.count a.1 ∧
          ‖(s.delta / normalRadius) • (a.2 : ℂ)‖ ≤ s.delta ∧
          zeroRead C (t, (s.delta / normalRadius) • (a.2 : ℂ)) = s.childMark a)),
    (``negativeImage, ← `(
      ∀ {Q : LevelTree} {m : ℕ} (s : SeamIndex Q m), Set (Stage Q m))),
    (``isCompact_negativeImage, ← `(
      ∀ {Q : LevelTree} {m : ℕ} (s : SeamIndex Q m), IsCompact (negativeImage s))),
    (``closedSeam_disjoint_negativeImage, ← `(
      ∀ {Q : LevelTree} {m : ℕ} (s : SeamIndex Q m), Disjoint (closedSeam Q m s) (negativeImage s))),
    (``RootSeam, ← `(
      LevelTree → ℕ → Type))]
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
  let moduleName := `B7ParentPatchCoordinates
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``NormalDisk, ← `(
      ℝ → Set ℂ))]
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
  let moduleName := `B7ParentIsotopy
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``radialRadius, ← `(
      ℝ → ℝ → ℝ → ℝ → ℝ)),
    (``radialNormal, ← `(
      ℝ → ℝ → ℝ → ℂ → ℂ)),
    (``radialNormal_outer, ← `(
      ∀ {δ R L : ℝ}, 0 < δ → δ < R → ∀ {z : ℂ}, ‖z‖ = R → radialNormal δ R L z = z)),
    (``timeScale, ← `(
      ℝ → unitInterval → ℝ)),
    (``radialDiskAt, ← `(
      ∀ {δ R lam : ℝ}, 0 < δ → δ < R → 0 < lam → lam < 1 → (unitInterval × NormalDisk R) → NormalDisk R))]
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
    (``parentIn, ← `(fun {Q : LevelTree} {m : ℕ} (s : SeamIndex Q m) =>
      blockIn Q m s.d (le_of_lt s.hd) s.parent)),
    (``attach, ← `(fun {Q : LevelTree} {m : ℕ} (s : SeamIndex Q m)
        (a : FiniteKinkPorts.OuterTorus s.count) =>
      CoreFramedTubeBridge.explicitAttachMap (Q.sign s.d s.parent) (fun _ => s.count) s.port a)),
    (``zeroRead, ← `(fun {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m}
        (C : SeamCollar B s) (p : ℝ × ℂ) => C.Γ ((p.1 : ℂ), p.2))),
    (``closedPatch, ← `(fun {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m}
        (C : SeamCollar B s) (r : ℝ) =>
      boundaryIn s ⁻¹' ((fun p : ℝ × ℂ => C.Γ ((p.1 : ℂ), p.2)) '' {p | ‖p.2‖ ≤ r}))),
    (``openPatch, ← `(fun {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m}
        (C : SeamCollar B s) (r : ℝ) =>
      boundaryIn s ⁻¹' ((fun p : ℝ × ℂ => C.Γ ((p.1 : ℂ), p.2)) '' {p | ‖p.2‖ < r}))),
    (``radialRadius, ← `(fun (δ R L a : ℝ) =>
      L * a + (1 - L) * R / (R - δ) * max 0 (a - δ))),
    (``radialNormal, ← `(fun (δ R L : ℝ) (z : ℂ) =>
      (L + (1 - L) * R / (R - δ) * max 0 (‖z‖ - δ) / max δ ‖z‖) • z)),
    (``timeScale, ← `(fun (lam : ℝ) (u : unitInterval) =>
      1 - u.val + u.val * lam))]
  for (name, rhs) in literals do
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
      ∀ {δ R lam : ℝ} (hδ : 0 < δ) (hR : δ < R) (hpos : 0 < lam) (hlt : lam < 1)
        (u : unitInterval) (z : NormalDisk R),
        (radialDiskAt hδ hR hpos hlt (u, z)).val =
          radialNormal δ R (timeScale lam u) z.val))
    let proof ← Term.elabTerm (← `(fun _ _ _ _ _ _ => rfl)) (some prop)
    Term.synthesizeSyntheticMVarsNoPostponing
    if (← instantiateMVars proof).hasMVar then
      throwError "Unresolved literal radius proof"
  logInfo "LITERAL_DISK_FORMULA_PASS"

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let mut roots : Array Name := #[]
  for moduleName in #[`B7ParentBoundary, `B7ParentPatches, `B7ParentPatchCoordinates, `B7ParentIsotopy] do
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
