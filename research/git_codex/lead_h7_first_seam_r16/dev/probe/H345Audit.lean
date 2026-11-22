import H345Sanity
import Lean

open Lean Elab Command
open Poincare4D Poincare4D.H345
open ContinuousMap

universe u
example : Section10Skeleton.H9Target.{u} =
    (∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M],
      (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
        Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) := rfl

example (labels : H2F.Diagram106Labels) :
    OwnH1LeavesR22 → OwnH2LeavesR2 labels → OwnH345Leaves labels → OwnH67Leaves labels →
      Section10Skeleton.H9Target.{u} :=
  poincare_of_all_named_leaves labels

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let modules : Array Name := #[`H345Joint, `H345Init, `H345Pairs, `H345Placement, `H345Motion, `H345Leaves, `H345Sanity]
  let mut owned : Array Name := #[]
  for mod in modules do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing H345 module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Prohibited flag on {n}"
    if (n.toString.splitOn "_unsafe_rec").length > 1 then
      throwError "Generated recursion companion {n}"

  let closure (roots : Array Name) : CommandElabM (Std.HashSet Name) := do
    let mut pending := roots
    let mut seen : Std.HashSet Name := {}
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown kernel dependency {n}"
      if ci.isUnsafe || ci.isPartial || (ci.isAxiom && !allowed.contains n) then
        throwError "Prohibited kernel dependency {n}"
      for d in ci.type.getUsedConstants do
        unless seen.contains d do pending := pending.push d
      if let some value := ci.value? true then
        for d in value.getUsedConstants do
          unless seen.contains d do pending := pending.push d
    return seen

  let checkRoute (root : Name) (needs : Array Name) : CommandElabM Nat := do
    unless owned.contains root do throwError "Missing owned root {root}"
    let deps ← closure #[root]
    for n in needs do
      unless deps.contains n do throwError "{root} does not depend on {n}"
    return deps.size

  let terminal := `Poincare4D.H345.poincare_of_all_named_leaves
  let some terminalType := env.find? terminal | throwError "Missing H9 root"
  for n in #[`Poincare4D.H345.OwnH1LeavesR22, `Poincare4D.H345.OwnH2LeavesR2,
      `Poincare4D.H345.OwnH345Leaves, `Poincare4D.H345.OwnH67Leaves,
      `Poincare4D.Section10Skeleton.H9Target] do
    unless terminalType.type.getUsedConstants.contains n do
      throwError "H9 root missing {n}"

  let terminalSize ← checkRoute terminal #[
    `Poincare4D.H345.anchoredH56_of_leaves,
    `Poincare4D.H1.Handle.I4C.improveTargets_of_geometry_R22,
    `Poincare4D.H2F.H2LeavesR2,
    `Poincare4D.H345.H5ReadR4.toPortR4,
    `Poincare4D.H7S.poincare_of_anchoredLeaves,
    `Poincare4D.H7S.h7Target_of_leaves,
    `Poincare4D.TopChainTerminal.ownProduct_of_blockCharts,
    `Poincare4D.TopChainTerminal.terminal_of_ownProduct]
  let _ ← checkRoute `Poincare4D.H345.H2Read.checkedJoint #[
    `Poincare4D.H345.initLeaf_of_h2_checks, `Poincare4D.H345.pairsLeaf_of_support]
  let _ ← checkRoute `Poincare4D.H345.H345Certificate.mk #[
    `Poincare4D.H345.CharacteristicCompareLeaf, `Poincare4D.H345.LiveWholeMotionLeaf]
  let _ ← checkRoute `Poincare4D.H345.threadingLeaf_of_row10Leaves #[
    `Poincare4D.R10F.row10Target_of_leaves, `Poincare4D.R10F.H4R4.placementOf]
  let _ ← checkRoute `Poincare4D.H345.H345Certificate.h3Hypotheses #[
    `Poincare4D.H2F.frame_morseProvenanceR2, `Poincare4D.H2F.frame_slabConventionR2]
  let _ ← checkRoute `Poincare4D.H345.unary_retained_operand #[
    `Poincare4D.R4NonVacuity.unary_explicit_data_nonempty]
  let _ ← checkRoute `Poincare4D.H345.no_zero_comparison_with_three #[
    `Poincare4D.H2F.compare3_ne_zero_of_three]

  let deps ← closure owned
  let usedAxioms := allowed.filter fun n => deps.contains n
  liftIO <| IO.println s!"H345Audit PASS: {owned.size} owned, {deps.size} dependencies, H9 closure {terminalSize}, axioms {usedAxioms}"
