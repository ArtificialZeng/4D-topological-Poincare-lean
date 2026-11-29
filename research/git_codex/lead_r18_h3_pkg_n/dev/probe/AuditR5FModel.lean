import H3YModelPackageR5F
import Lean

/-! # AuditR5FModel — Probe audit of all 10 owned H3Y MODEL modules & gate roots T1–T3.
Verifies:
1. Every owned constant across the 10 modules has no `axiom`/`unsafe`/`partial`/`implemented_by`/`_unsafe_rec`;
2. T1 (`activePackageR5F_inhabited`), T2 (`bActiveModelSceneR5F`, `bActiveModelPackageR5F`,
   `bActiveModel_is_active`), and T3 (`bActiveModel_obstruction_free`) exist with the exact
   required types and have transitive kernel dependency closure ⊆ `{propext, Classical.choice, Quot.sound}`. -/

open Lean Elab Command
open Set Function Metric Topology TopologicalSpace
open Poincare4D Poincare4D.H3Y Poincare4D.H3Y.Model

noncomputable section

-- Exact type checks for T1, T2, T3:
example : ∃ S : Poincare4D.H3Y.H3SceneR5F, Poincare4D.H3Y.ActivePackageR5F S :=
  Poincare4D.H3Y.activePackageR5F_inhabited

example : Poincare4D.H3Y.H3SceneR5F := Poincare4D.H3Y.Model.bActiveModelSceneR5F
example : Poincare4D.H3Y.PackageR5F Poincare4D.H3Y.Model.bActiveModelSceneR5F :=
  Poincare4D.H3Y.bActiveModelPackageR5F
example : Poincare4D.H3Y.ActivePackageR5F Poincare4D.H3Y.Model.bActiveModelSceneR5F :=
  Poincare4D.H3Y.bActiveModel_is_active

example :
    5 ≤ bActiveModelSceneR5F.slabCount ∧
    (0 < bActiveModelSceneR5F.Bcount 1) ∧
    (∀ i, PathConnectedSpace (bActiveModelSceneR5F.Xmiddle i)) ∧
    (bActiveModelPackageR5F.middle.Bpair 1 0).first ≠ (bActiveModelPackageR5F.middle.Bpair 1 0).second ∧
    (∀ i x, bActiveModelSceneR5F.charBHeight i x = bActiveModelSceneR5F.Bcut1 i) ∧
    (∀ i x, bActiveModelSceneR5F.charXHeight i x = bActiveModelSceneR5F.Xcut1 i) ∧
    (∀ i, Bijective (bActiveModelSceneR5F.unverifiedMap i)) ∧
    (∀ i j, RelativeGaugeExtension (rootR_pos _)
      (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.seamGauge
      (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.outerGauge) ∧
    (∀ i j, RelativeGaugeExtension (rootR_pos _)
      (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.seamGauge
      (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.outerGauge) ∧
    (∀ i j, range (bActiveModelPackageR5F.middle.BminusCollar i j).frame ⊆
      bActiveModelPackageR5F.middle.BminusCarrier i j) :=
  Poincare4D.H3Y.bActiveModel_obstruction_free

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let modules : Array Name := #[
    `H3YModelNegHelper, `H3YModelNegDomains, `H3YModelNegligible, `H3YModelNegChain,
    `H3YModelBMono, `H3YModelBStage, `H3YModelBCompl, `H3YModelLift,
    `H3YModelMiddleR5F, `H3YModelPackageR5F]
  let mut owned : Array Name := #[]
  for mod in modules do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Prohibited declaration flag on {n}"
    if (n.toString.splitOn "_unsafe_rec").length > 1 then
      throwError "Generated recursion companion {n}"
  let used (ci : ConstantInfo) : Array Name :=
    ci.type.getUsedConstants ++ ((ci.value? true).map fun e => e.getUsedConstants).getD #[]
  let roots : Array Name := #[
    `Poincare4D.H3Y.activePackageR5F_inhabited,
    `Poincare4D.H3Y.Model.bActiveModelSceneR5F,
    `Poincare4D.H3Y.bActiveModelPackageR5F,
    `Poincare4D.H3Y.bActiveModel_is_active,
    `Poincare4D.H3Y.bActiveModel_obstruction_free]
  for n in roots do
    unless owned.contains n do throwError "Missing owned root {n}"
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown kernel dependency {n}"
      if ci.isUnsafe || ci.isPartial || (ci.isAxiom && !allowed.contains n) then
        throwError "Prohibited kernel dependency {n}"
      for d in used ci do
        unless seen.contains d do pending := pending.push d
  logInfo m!"H3Y MODEL R5F audit passed: owned={owned.size}, closure={seen.size}"

#print axioms Poincare4D.H3Y.activePackageR5F_inhabited
#print axioms Poincare4D.H3Y.Model.bActiveModelSceneR5F
#print axioms Poincare4D.H3Y.bActiveModelPackageR5F
#print axioms Poincare4D.H3Y.bActiveModel_is_active
#print axioms Poincare4D.H3Y.bActiveModel_obstruction_free
