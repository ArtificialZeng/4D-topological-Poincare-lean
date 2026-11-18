import ActualUnaryShellVanKampen
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualFrontier
open Lean Elab Command Set Metric Real Topology Filter Function CategoryTheory
open scoped unitInterval
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters)
open DifferentialGeometry.Topology.VanKampen

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let check (n m : Name) (stx : TSyntax `term) : CommandElabM Unit := do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {n}"
    let some ci := env.find? n | throwError "Missing declaration {n}"
    unless (← liftTermElabM do
      let expected ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      Meta.isDefEq ci.type expected) do
      throwError "Exact type mismatch for {n}: {ci.type}"
    logInfo m!"EXACT_TYPE_PASS {n}"
  check ``unaryShellRadialChart_openEmbedding `ActualUnaryShellRadialChart (← `(
    ∀ (T : LevelTree) (b : End T) (n : ℕ), IsOpenEmbedding (unaryShellRadialChart T b n)))
  check ``unaryShellRadialChart_childInterior_iff `ActualUnaryShellRadialChart (← `(
    ∀ (T : LevelTree) (b : End T) (n : ℕ), T.kinkCount n (b.val n) = 1 →
      ∀ p : unaryRawRadialGuard T b n,
        unaryShellRadialChart T b n p ∈ interior (signedTube T b (n+1)) ↔ ‖p.val.2‖ < 2))
  check ``exists_unaryRawInnerRadius `ActualUnaryShellRadialMargins (← `(
    ∀ (T : LevelTree) (b : End T) (n : ℕ), T.kinkCount n (b.val n) = 1 →
      ∃ r : ℝ, 0 < r ∧ r < 2 ∧ signedTube T b (n+2) ⊆ physicalRadialOpenDisk T b n r))
  check ``unaryShellCover_union `ActualUnaryShellOpenCover (← `(
    ∀ (T : LevelTree) (b : End T) (d e : ℕ) (W : UnaryShellRadialWindow T b (d+e)),
      unaryShellCoverLeft T b d e W ∪ unaryShellCoverRight T b d e W = univ))
  check ``unaryShellOverlapHomeomorph `ActualUnaryShellOpenCover (← `(
    ∀ (T : LevelTree) (b : End T) (d e : ℕ) (W : UnaryShellRadialWindow T b (d+e)),
      rawUnaryShellAnnulus W ≃ₜ (unaryShellCoverLeft T b d e W ∩ unaryShellCoverRight T b d e W : Set _)))
  check ``signedFiniteShell_pathConnected `ActualUnaryShellPathConnected (← `(
    ∀ (T : LevelTree) (b : End T) (d : ℕ), UnarySignedTail T b d →
      ∀ e : ℕ, PathConnectedSpace (signedFiniteShell T b d e)))
  check ``unaryShellLeftDeformation `ActualUnaryShellSideDeformations (← `(
    ∀ (T : LevelTree) (b : End T) (d e : ℕ) (W : UnaryShellRadialWindow T b (d+e)),
      ShellDeformation (unaryShellCoverLeft T b d e W) (signedFiniteShell T b d e)))
  check ``unaryShellRightDeformation `ActualUnaryShellSideDeformations (← `(
    ∀ (T : LevelTree) (b : End T) (d e : ℕ) (W : UnaryShellRadialWindow T b (d+e)),
      ShellDeformation (unaryShellCoverRight T b d e W) (signedClosedShell T b (d+e+1))))
  check ``unaryShellOverlapDeformation `ActualUnaryShellOverlapDeformation (← `(
    ∀ (T : LevelTree) (b : End T) (d e : ℕ) (W : UnaryShellRadialWindow T b (d+e)),
      ShellDeformation ↥(unaryShellCoverLeft T b d e W ∩ unaryShellCoverRight T b d e W : Set _)
        ActualDesignDatum.InnerBoundaryParameters))
  check ``unaryClosedShellBasedPushout `ActualUnaryShellVanKampen (← `(
    ∀ (T : LevelTree) (b : End T) (d e : ℕ) (hu : UnarySignedTail T b d),
      UnaryClosedShellBasedPushout T b d e (hu (d+e) (Nat.le_add_right d e))))

  let owned := #[`ActualUnaryShellRadialGuard, `ActualUnaryShellRadialChart,
    `ActualUnaryShellRadialMargins, `ActualUnaryShellOpenCover, `ActualUnaryShellRadialClamp,
    `ActualUnaryShellLeftClamp, `ActualUnaryShellRightClamp, `ActualUnaryShellOverlapClamp,
    `ActualUnaryShellPathConnected, `ActualUnaryShellDeformationBasic, `ActualUnaryShellMark,
    `ActualUnaryShellSideDeformations, `ActualUnaryShellOverlapDeformation,
    `ActualUnaryShellDeformation, `ActualUnaryShellVanKampen]
  let mut roots : Array Name := #[]
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "Missing owned declarations in {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected declaration origin {n}"
      let some ci := env.find? n | throwError "Unresolved owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
    roots := roots ++ data.constNames
    logInfo m!"OWNED_MODULE {m} declarations={data.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for d in structural do
        unless seen.contains d do pending := pending.push d
      for e in values.push ci.type do
        for d in e.getUsedConstants do
          unless seen.contains d do pending := pending.push d
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  for (m,n) in #[
      (`ActualWhiteheadPrototypeExterior, ``ActualDesignDatum.prototypeOpenChart),
      (`ActualUnaryTailShellCoordinates, ``signedBranchChild_read),
      (`ActualUnaryTailShellExterior, ``signedClosedShellHomeomorph),
      (`ActualUnaryTailShellInterface, ``signedSharedTorusHomeomorph),
      (`ActualUnaryTailShellSets, ``signedFiniteShell_succ),
      (`DifferentialGeometry.Topology.VanKampen.Based, ``fundamentalGroup_isPushout),
      (`ActualUnaryShellBasedSquare, ``UnaryClosedShellBasedPushout)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualUnaryShellVanKampenAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms signedFiniteShell_pathConnected
#print axioms unaryShellLeftDeformation
#print axioms unaryClosedShellBasedPushout

end Poincare4D.ActualFrontier
