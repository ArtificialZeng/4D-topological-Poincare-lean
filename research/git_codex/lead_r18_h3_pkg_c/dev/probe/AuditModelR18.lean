import H3YModelNegHelper
import H3YModelNegHalf
import H3YModelNegDomains
import H3YModelNegLift
import H3YModelNegligible
import H3YModelNegChain
import H3YModelLift
import H3YModelBMono
import H3YModelBStage
import H3YModelBCompl
import H3YModelMiddleR5F
import H3YModelPackageR5F
import H3YPortR5F
import Lean

/-! # AuditModelR18 — Gate-root, constant, and axiom audit for `LEAD-R18-C` (MODEL)
HONESTY LABEL: this audits a MODEL in `ModelFour` (`ℝ × ModelFour`) showing that the R5F
contract is coherent on a B-active configuration. It is NOT the anchored H2/H3 object and
closes no leaf of H3. -/

noncomputable section GateRootChecks
open Set Function
open Poincare4D.H3Y

-- T1: exact inhabitedness signature
example : ∃ S : Poincare4D.H3Y.H3SceneR5F, Poincare4D.H3Y.ActivePackageR5F S :=
  Poincare4D.H3Y.activePackageR5F_inhabited

-- T2: closed terms with no hypotheses
example : Poincare4D.H3Y.H3SceneR5F :=
  Poincare4D.H3Y.bActiveModelSceneR5F

example : Poincare4D.H3Y.PackageR5F Poincare4D.H3Y.bActiveModelSceneR5F :=
  Poincare4D.H3Y.bActiveModelPackageR5F

example : Poincare4D.H3Y.ActivePackageR5F Poincare4D.H3Y.bActiveModelSceneR5F :=
  Poincare4D.H3Y.bActiveModel_is_active

-- T3: exact non-degeneracy / obstruction-free statement from brief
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

end GateRootChecks

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let r18Modules : Array Name := #[
    `H3YModelNegHelper, `H3YModelNegLift, `H3YModelNegHalf, `H3YModelNegDomains,
    `H3YModelNegligible, `H3YModelNegChain, `H3YModelBMono, `H3YModelBStage,
    `H3YModelBCompl, `H3YModelLift, `H3YModelMiddleR5F, `H3YModelPackageR5F]
  let mut owned : Array Name := #[]
  for mod in r18Modules do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing R18 module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Prohibited declaration flag on {n}"
    if (n.toString.splitOn "_unsafe_rec").length > 1 then
      throwError "Generated recursion companion {n}"

  let used (ci : ConstantInfo) : Array Name :=
    ci.type.getUsedConstants ++ ((ci.value? true).map fun e => e.getUsedConstants).getD #[]
  let checkClosure (roots : Array Name) : CommandElabM (Std.HashSet Name × Array Name) := do
    let mut pending := roots
    let mut seen : Std.HashSet Name := {}
    let mut axiomsFound : Array Name := #[]
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      unless seen.contains n do
        seen := seen.insert n
        let some ci := env.find? n | throwError "Unknown kernel dependency {n}"
        if ci.isUnsafe || ci.isPartial then
          throwError "Unsafe or partial kernel dependency {n}"
        if ci.isAxiom then
          unless allowed.contains n do
            throwError "Non-standard axiom {n}"
          unless axiomsFound.contains n do
            axiomsFound := axiomsFound.push n
        for d in used ci do
          unless seen.contains d do pending := pending.push d
    return (seen, axiomsFound)

  let gateRoots : Array Name := #[
    `Poincare4D.H3Y.activePackageR5F_inhabited,
    `Poincare4D.H3Y.bActiveModelSceneR5F,
    `Poincare4D.H3Y.bActiveModelPackageR5F,
    `Poincare4D.H3Y.bActiveModel_is_active,
    `Poincare4D.H3Y.bActiveModel_obstruction_free]
  for r in gateRoots do
    unless owned.contains r do throwError "Gate root {r} not in owned R18 modules"
  let (allSeen, allAxioms) ← checkClosure (owned ++ gateRoots)
  logInfo m!"LEAD-R18-C audit passed: r18_modules={r18Modules.size}, owned_consts={owned.size}, transitive_closure={allSeen.size}, axioms={allAxioms}"

#print axioms Poincare4D.H3Y.activePackageR5F_inhabited
#print axioms Poincare4D.H3Y.bActiveModelSceneR5F
#print axioms Poincare4D.H3Y.bActiveModelPackageR5F
#print axioms Poincare4D.H3Y.bActiveModel_is_active
#print axioms Poincare4D.H3Y.bActiveModel_obstruction_free
