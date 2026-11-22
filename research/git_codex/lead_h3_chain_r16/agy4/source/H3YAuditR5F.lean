import H3YPortR5F
import H3YModelTower
import Lean

/-! # H3YAuditR5F — Combined R5F gate-root, axiom, and hygiene audit
Imports ALL 13 officially built `H3Y*` modules together (`H3YPortR5F` + `H3YModelTower`) and verifies:
1. Every owned `H3Y*` declaration has no `axiom`/`unsafe`/`partial`/`implemented_by`/`_unsafe_rec`;
2. Every built gate root (T1 statements & checks, T3 named-leaves reduction to frozen `PackageR3` +
   `CassonExtensionLeaf`, and the built T2 MODEL geometry/framing foundations including
   `modelFramingRead_defect_zero`, `dStd_eq_aStd_iff`, `simplyConnected_of_union`) exists in the
   owned set and has transitive kernel dependency closure ⊆ `{propext, Classical.choice, Quot.sound}`;
3. Legacy universal `ExportChecks.identified` does not enter the R5F core reduction closure. -/

open Lean Elab Command
open Poincare4D Poincare4D.H3Y

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let modules : Array Name := #[
    `H3YGaugeR5F, `H3YFramingR5F, `H3YSceneR5F, `H3YStatementsR5F, `H3YChecksR5F,
    `H3YLeavesR5F, `H3YPortR5F, `H3YModelContract, `H3YModelSvK, `H3YModelPsi,
    `H3YModelSpace, `H3YModelSheets, `H3YModelTower]
  let mut owned : Array Name := #[]
  for mod in modules do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing H3Y module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Prohibited declaration flag on {n}"
    if (n.toString.splitOn "_unsafe_rec").length > 1 then
      throwError "Generated recursion companion {n}"
  let used (ci : ConstantInfo) : Array Name :=
    ci.type.getUsedConstants ++ ((ci.value? true).map fun e => e.getUsedConstants).getD #[]
  let check (roots : Array Name) : CommandElabM (Std.HashSet Name) := do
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
    return seen

  let coreRoots : Array Name := #[
    `Poincare4D.H3Y.H2CharacteristicHeightNorm,
    `Poincare4D.H3Y.CanonicalPackageR5F,
    `Poincare4D.H3Y.CanonicalPackageR5F.toR3,
    `Poincare4D.H3Y.CanonicalPackageR5F.selected_middle,
    `Poincare4D.H3Y.CanonicalPackageR5F.casson_leaf,
    `Poincare4D.H3Y.h3Target_of_named_leaves_R5F,
    `Poincare4D.H3Y.r5f_implies_h2CharacteristicHeightNorm,
    `Poincare4D.H3Y.r5f_framing_gauge_extension,
    `Poincare4D.H3Y.r5f_source_frames_in_tower]
  let modelRoots : Array Name := #[
    `Poincare4D.H3Y.Model.simplyConnected_of_union,
    `Poincare4D.H3Y.Model.psi,
    `Poincare4D.H3Y.Model.dStd_eq_aStd_iff,
    `Poincare4D.H3Y.Model.modelTargetFrame_isEmbedding,
    `Poincare4D.H3Y.Model.modelFramingRead_defect_zero]
  let checkRoots : Array Name := #[
    `Poincare4D.H3Y.full_twist_gauge_nonzero,
    `Poincare4D.H3Y.active_B_Xcharacteristic_height_constant,
    `Poincare4D.H3Y.r5f_slabCount_ge_five,
    `Poincare4D.H3Y.r5f_short_slab_empty,
    `Poincare4D.H3Y.r5f_blocks_nonconstant_heights,
    `Poincare4D.H3Y.r5f_blocks_plus_root_hit,
    `Poincare4D.H3Y.r5f_blocks_minus_root_hit,
    `Poincare4D.H3Y.r5f_blocks_unjoined_Btower,
    `Poincare4D.H3Y.r5f_blocks_covered_M2_component,
    `Poincare4D.H3Y.r5f_excludes_positive_N7_segment,
    `Poincare4D.H3Y.r5f_old_universal_ident_impossible,
    `Poincare4D.H3Y.r5f_excludes_trapped_kept_a]
  for n in coreRoots ++ modelRoots ++ checkRoots do
    unless owned.contains n do throwError "Missing owned root {n}"
  let core ← check coreRoots
  if core.contains `Poincare4D.H345.R3.ExportChecks.identified then
    throwError "Legacy universal ExportChecks.identified leaked into R5F core closure"
  let model ← check modelRoots
  let checks ← check checkRoots
  logInfo m!"H3Y R5F audit passed: owned={owned.size}, core={core.size}, model={model.size}, checks={checks.size}"

#print axioms Poincare4D.H3Y.h3Target_of_named_leaves_R5F
#print axioms Poincare4D.H3Y.r5f_implies_h2CharacteristicHeightNorm
#print axioms Poincare4D.H3Y.r5f_framing_gauge_extension
#print axioms Poincare4D.H3Y.Model.modelFramingRead_defect_zero
