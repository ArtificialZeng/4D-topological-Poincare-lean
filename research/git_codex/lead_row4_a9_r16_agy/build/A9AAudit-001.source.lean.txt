import A9ARefute
import A9AUnfoldChartRank
import A9AGlobalWindows
import Lean

/-!
# A9AAudit: Throwing audit for LEAD-R16-AGY-A9

Verifies exact types, source-module bindings, standard-three axioms (`propext`,
`Classical.choice`, `Quot.sound`) across the entire dependency closure, absence of
`sorryAx` / `unsafe` / `partial` / `implemented_by`, and exclusion of the refuted
two-sided `CompressionNormalTube` interface.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Lean Elab Command
open scoped ContDiff
open Poincare4D.A9A
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2
open Poincare4D.Row4Design Poincare4D.GPL.Global
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)

-- Exact-type checks: T1 refutation of frozen statements
example : ¬ torusTransverseOnceTarget := not_torusTransverseOnceTarget

example (Q : LevelTree) (h : Nonempty (PortIndex Q 1)) : IsEmpty (Row3Geometry Q) :=
  row3Geometry_isEmpty_of_port Q h

example (Q : LevelTree) (G : Poincare4D.PlacementContractR3.GeometricTower Q 2) (pin : BlockPin G) :
    ¬ ∃ (R : Row3Output (Poincare4D.SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q),
        RootChartsCompatible G.smoothStage E.charts ∧
        (∀ a, Nonempty (NormalCrossings (E.core_immersion a))) ∧ Nonempty (Row3WhitneyDual R E) :=
  not_a9_of_tower Q G pin

example (h : ∃ (Q : LevelTree) (G : Poincare4D.PlacementContractR3.GeometricTower Q 2), BlockPin G) :
    ¬ a9Target :=
  not_a9Target_of_exists_tower h

-- Exact-type checks: T2 cap-fold removal, homotopy, and native rank 2
example (ρ : ℝ) : deriv unfoldR1 ρ ≠ 0 ∨ deriv unfoldR2 ρ ≠ 0 := unfoldR12_deriv_ne_zero ρ

example (β : S1) {δ : ℝ} (hδ : 0 < δ) (hw : δ ≤ 1 / 7) (b : Bool) (θ : ℝ) {s : ℝ} (hs : s ≤ 1 / 3) :
    Function.Injective (fderiv ℝ (unfoldedRoundingRead β δ b) (θ, s)) :=
  unfoldedRoundingRead_rank_two β hδ hw b θ hs

example {Q : LevelTree} (R : Row3Output (Poincare4D.SpinesR3Assembly.finiteSpines Q 2))
    (a : PortIndex Q 1) {δ : ℝ} (hδ : 0 < δ) (hw : δ ≤ 1 / 7) :
    (R.compression a.1 a.2).sphere.HomotopyRel (row3UnfoldedRounded R a hδ hw)
      (TorusCompression.piece true) :=
  row3UnfoldedRoundedFromOriginal R a hδ hw

example {Q : LevelTree} (R : Row3Output (Poincare4D.SpinesR3Assembly.finiteSpines Q 2))
    (a : PortIndex Q 1) {δ : ℝ} (hδ : 0 < δ) (hw : δ ≤ 1 / 7) :
    (row3InwardRounded R a hδ hw).HomotopyRel (row3UnfoldedRounded R a hδ hw)
      (TorusCompression.piece true) :=
  row3UnfoldedRoundedFromInward R a hδ hw

example {Q : LevelTree} (R : Row3Output (Poincare4D.SpinesR3Assembly.finiteSpines Q 2))
    (a : PortIndex Q 1) {δ : ℝ} (hδ : 0 < δ) (hw : δ ≤ 1 / 7) :
    (R.compression a.1 a.2).sphere.Homotopic (row3UnfoldedRounded R a hδ hw) :=
  row3UnfoldedRounded_from_compression R a hδ hw

example (β : S1) {δ : ℝ} (hδ : 0 < δ) (hw : δ ≤ 1 / 7) (b : Bool) (θ₀ : ℝ) :
    let p := compressionMeridian (Circle.exp θ₀) b (1 / 7)
    let w₀ := compressionChartAt p p
    ContDiffAt ℝ ∞ (chartUnfoldedRead p β δ b) w₀ ∧
      Function.Injective (fderiv ℝ (chartUnfoldedRead p β δ b) w₀) :=
  nativeChart_cutoff_rank_two β hδ hw b θ₀

-- Exact-type checks: T3 globalisation and compiled reductions
example (hcap : CapInteriorSmoothingTarget) (hpair : ParallelCapWhitneyPairingTarget) :
    torusCompressionBridgeTargetInward :=
  torusCompressionBridgeTargetInward_of_parts hcap hpair

example (hgeom : CompatibleInwardGeometryTarget) (hcap : CapInteriorSmoothingTarget)
    (hpair : ParallelCapWhitneyPairingTarget) : a9TargetInward :=
  a9TargetInward_of_parts hgeom hcap hpair

run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[
    `A9AHandleBoundary, `A9ARefute,
    `A9AUnfoldProfile, `A9AUnfoldRead, `A9AUnfoldCap, `A9AUnfoldSphere, `A9AUnfoldChartRank,
    `A9AGlobalWindows]
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "MISSING_MODULE {m}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "EMPTY_MODULE {m}"
    owned := owned ++ names
    logInfo m!"A9A_MODULE {m} OWNED {names.size}"
  for (n, m) in #[
      (`Poincare4D.Row4Design.a9Target, `R4DStatements),
      (`Poincare4D.Thm51Rows34.R2.torusTransverseOnceTarget, `R34Row3R2),
      (`Poincare4D.Thm51Rows34.R2.torusCompressionBridgeTarget, `R34Row3R2),
      (`Poincare4D.GPL.Global.globalDiskTransversality_holds, `GPLGlobalResult),
      (`Poincare4D.GPL.Global.compactWindow_holds, `GPLCompactWindowSupply),
      (`Poincare4D.Thm51Rows34.row3InwardRoundedFromOriginal, `GPLRow3InwardRounding),
      (`Poincare4D.Thm51Rows34.row3Rim_exists_misses_attach, `GPLRow3FaceRim),
      (`Poincare4D.Row4Design.pairing_of_whitneyPaired, `R4DAssembly)] do
    let some i := env.getModuleIdxFor? n | throwError "MISSING_BINDING {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "WRONG_SOURCE_MODULE {n}: got {env.header.moduleNames[i.toNat]!}, expected {m}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let keyRoots : Array Name := #[
    `Poincare4D.A9A.not_torusTransverseOnceTarget,
    `Poincare4D.A9A.not_a9_of_tower,
    `Poincare4D.A9A.not_a9Target_of_exists_tower,
    `Poincare4D.A9A.unfoldedRoundingRead_rank_two,
    `Poincare4D.A9A.row3UnfoldedRounded_from_compression,
    `Poincare4D.A9A.row3UnfoldedRoundedFromInward,
    `Poincare4D.A9A.row3UnfoldedRounded_meridian,
    `Poincare4D.A9A.nativeChart_unfolded_smooth_and_rank_two,
    `Poincare4D.A9A.nativeChart_cutoff_rank_two,
    `Poincare4D.A9A.inwardTorus_homotopic_torus,
    `Poincare4D.A9A.a9_transverse_step_from_unfolded,
    `Poincare4D.A9A.torusCompressionBridgeTargetInward_of_parts,
    `Poincare4D.A9A.a9TargetInward_of_parts]
  for n in keyRoots do
    let axs ← collectAxioms n
    unless axs.all allowed.contains do
      throwError "NONSTANDARD_AXIOMS for {n}: {axs}"
    logInfo m!"A9A_ROOT_AXIOMS {n} {axs}"
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISALLOWED_OWNED {n}"
  let forbidden : Array Name := #[
    `Poincare4D.Thm51Rows34.CompressionNormalTube,
    `Poincare4D.Thm51Rows34.roundingProfile,
    `Poincare4D.Thm51Rows34.roundedCompression,
    `Poincare4D.Thm51Rows34.row3CollaredNormalTube_of_extension]
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "UNKNOWN_CLOSURE {n}"
    if forbidden.contains n then throwError "FORBIDDEN_TWO_SIDED_DEP {n}"
    if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_OR_PARTIAL_IN_CLOSURE {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "NONSTANDARD_AXIOM_IN_CLOSURE {n}"
      axs := axs.push n
    pending := pending ++ ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then
      pending := pending ++ v.getUsedConstants
    match ci with
    | .inductInfo v => pending := pending ++ v.ctors.toArray
    | .recInfo v => for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
    | _ => pure ()
  logInfo m!"A9A_AUDIT_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axs}"
