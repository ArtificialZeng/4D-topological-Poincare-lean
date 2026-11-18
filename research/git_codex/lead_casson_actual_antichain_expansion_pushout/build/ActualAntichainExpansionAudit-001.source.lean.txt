import ActualAntichainExpansionPushout
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualFrontier.AntichainExpansion
open Lean Elab Command Set Metric Topology Function CategoryTheory
open scoped unitInterval
open FiniteBranchingPlumbingTower (LevelTree)
open ActualDesignDatum (InnerBoundaryParameters innerPeripheralBase wholeInnerBoundaryParameter)
open ActualDesignOpenCharts (openStage_props toPair_parameterGauge)
open ActualSignedRamifiedDesignBridge (parameterGauge)
open ActualDepthDesign (stdPath)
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
  check ``collarChart_inside `ActualAntichainExpansionChart (← `(
    ∀ {T : LevelTree} (E : AntichainExpansion T) (p : E.chartGuard),
      E.collarChart p ∈ interior (shellVertexTube T E.root) \
        ⋃ a ∈ E.leaves, ⋃ _ : a ≠ E.address, shellVertexTube T a))
  check ``rawClosedTwo_subset_guard `ActualAntichainExpansionChart (← `(
    ∀ {T : LevelTree} (E : AntichainExpansion T), rawRadialClosedDisk 2 ⊆ E.chartGuard))
  check ``collarChart_tubeInterior_iff `ActualAntichainExpansionChart (← `(
    ∀ {T : LevelTree} (E : AntichainExpansion T) (p : E.chartGuard),
      E.collarChart p ∈ interior (shellVertexTube T E.address) ↔ ‖p.val.2‖ < 2))
  check ``exists_rawInnerRadius `ActualAntichainExpansionMargins (← `(
    ∀ {T : LevelTree} (E : AntichainExpansion T),
      ∃ r : ℝ, 0 < r ∧ r < 2 ∧
        (⋃ j, portChildTube T (E.depth+1) E.vertex j) ⊆ E.openDisk r))
  check ``exists_radialWindow `ActualAntichainExpansionMargins (← `(
    ∀ {T : LevelTree} (E : AntichainExpansion T), Nonempty E.RadialWindow))
  check ``overlapHomeomorph `ActualAntichainExpansionCover (← `(
    ∀ {T : LevelTree} (E : AntichainExpansion T) (W : E.RadialWindow),
      E.rawAnnulus W ≃ₜ ↥(E.leftOpen W ∩ E.rightOpen W : Set _)))
  check ``rightMark_read `ActualAntichainExpansionMark (← `(
    ∀ {T : LevelTree} (E : AntichainExpansion T) (p : InnerBoundaryParameters),
      (E.rightMark p).val =
        stdPath T (E.depth+1) E.vertex
          (parameterGauge true E.incomingSign (wholeInnerBoundaryParameter p))))
  check ``leftDeformation `ActualAntichainExpansionDeformations (← `(
    ∀ {T : LevelTree} (E : AntichainExpansion T) (W : E.RadialWindow),
      ShellDeformation (E.leftOpen W) (actualAntichainShell T E.root E.leaves)))
  check ``rightDeformation `ActualAntichainExpansionDeformations (← `(
    ∀ {T : LevelTree} (E : AntichainExpansion T) (W : E.RadialWindow),
      ShellDeformation (E.rightOpen W) (multiChildShell T (E.depth+1) E.vertex)))
  check ``overlapDeformation `ActualAntichainExpansionDeformations (← `(
    ∀ {T : LevelTree} (E : AntichainExpansion T) (W : E.RadialWindow),
      ShellDeformation ↥(E.leftOpen W ∩ E.rightOpen W : Set _) InnerBoundaryParameters))
  check ``total_eq_replaced_holes `ActualAntichainExpansionPushout (← `(
    ∀ {T : LevelTree} (E : AntichainExpansion T),
      E.total = shellVertexTube T E.root \
        ((⋃ b ∈ E.leaves, ⋃ _ : b ≠ E.address, interior (shellVertexTube T b)) ∪
          ⋃ j, interior (portChildTube T (E.depth+1) E.vertex j))))
  check ``closedBasedPushout `ActualAntichainExpansionPushout (← `(
    ∀ {T : LevelTree} (E : AntichainExpansion T),
      IsPushout
        (GrpCat.ofHom (FundamentalGroup.map E.leftMark innerPeripheralBase))
        (GrpCat.ofHom (FundamentalGroup.map
          (multiChildOuterMark T (E.depth+1) E.vertex E.incomingSign) innerPeripheralBase))
        (GrpCat.ofHom (FundamentalGroup.map E.oldIntoTotal (E.leftMark innerPeripheralBase)))
        (GrpCat.ofHom (FundamentalGroup.map E.newIntoTotal (E.rightMark innerPeripheralBase)))))

  let owned := #[`ActualAntichainExpansionChart, `ActualAntichainExpansionMargins,
    `ActualAntichainExpansionCover, `ActualAntichainExpansionRightClamp,
    `ActualAntichainExpansionLeftClamp, `ActualAntichainExpansionMark,
    `ActualAntichainExpansionOverlapClamp, `ActualAntichainExpansionDeformations,
    `ActualAntichainExpansionPushout]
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
      (`DesignOpenCharts, ``openStage_props),
      (`DesignOpenCharts, ``toPair_parameterGauge),
      (`ActualAntichainShellOverlap, ``actualAntichainShell_inter_multiChildShell),
      (`ActualAntichainShellOverlap, ``actualAntichainShell_union_multiChildShell),
      (`ActualFiniteAntichainShell, ``actualAntichainShell_pathConnected),
      (`ActualMultiChildShellConnectivity, ``multiChildShell_pathConnected),
      (`ActualSelectedShellSharedPort, ``multiChildOuterMark_read),
      (`ActualUnaryShellRadialGuard, ``exists_larger_rawRadialClosedDisk_subset),
      (`ActualUnaryShellRadialClamp, ``rawInterpolateToRim),
      (`ActualUnaryShellRadialClamp, ``rawRightClamp),
      (`DifferentialGeometry.Topology.VanKampen.Based, ``fundamentalGroup_isPushout)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualAntichainExpansionAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms exists_radialWindow
#print axioms overlapHomeomorph
#print axioms leftDeformation
#print axioms rightDeformation
#print axioms overlapDeformation
#print axioms closedBasedPushout

end Poincare4D.ActualFrontier.AntichainExpansion
