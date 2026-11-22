import B2S5OriginalDisk
import Lean

open scoped ContDiff Manifold

namespace Poincare4D.B2S

#check (literal_b2s5_disk : B2S5Disk)
#check (literal_b2s5_disk :
  ∀ (L : Type) [TopologicalSpace L] [ChartedSpace E4 L]
    [IsManifold 𝓘(ℝ,E4) ∞ L] [T2Space L] [SecondCountableTopology L]
    (D : DiskInput L), Nonempty (RadialDisk D))

example : B2S5Disk =
    (∀ (L : Type) [TopologicalSpace L] [ChartedSpace E4 L]
      [IsManifold 𝓘(ℝ,E4) ∞ L] [T2Space L] [SecondCountableTopology L]
      (D : DiskInput L), Nonempty (RadialDisk D)) := rfl

#print axioms literal_b2s5_disk

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let terminal := ns ++ `literal_b2s5_disk
  let boundaryTarget := ns ++ `ManifoldRank.BoundaryRankTarget
  let boundary := ns ++ `ManifoldRank.boundaryRankTarget_holds
  let avoidance := ns ++ `manifold_disk_curve_avoidance
  let prepared := ns ++ `exists_manifold_disk_avoiding_with_boundary_rank
  let annulus := ns ++ `ManifoldRankAnnulus
  let circle := ns ++ `exists_open_injOn_of_manifold_circle
  let repair := ns ++ `exists_manifold_rank_disk_with_protected_annulus
  let consumer := ns ++ `radial_disk_of_manifold_rank_repair
  let shell := mkPrivateNameCore `B2SInteriorRank (ns ++ `exists_closed_annulus_subset)
  let solver := `Poincare4D.ActualRelativeImmersionOpenHomotopy.relativeImmersionOpenHomotopy_raw
  let atlas := ns ++ `AtlasBridge.atlasIdentity
  let atlasInterior := ns ++ `AtlasBridge.halfSpaceInterior
  let radial := ns ++ `radial_disk_of_protected_annulus
  let finite := ns ++ `manifold_disk_self_finite_of_protected_annulus
  let pairs := ns ++ `radial_disk_of_finite_pairs
  let supported := ns ++ `radial_disk_of_finite_pairs_with_source
  let shift := ns ++ `exists_general_radial_source_shift
  let sourceShift := ns ++ `finite_source_shift
  let actualSelf := `Poincare4D.ActualControlledSelfTransversality.controlledSelfTransversality_raw
  let pinned := #[
    (ns ++ `B2S5Disk, `B2SLocalStatements),
    (ns ++ `DiskInput, `B2SLocalStatements), (ns ++ `RadialDisk, `B2SLocalStatements),
    (boundaryTarget,`B2SManifoldRankTarget), (boundary,`B2SManifoldBoundaryRank),
    (avoidance,`B2SManifoldCurveAvoidance), (prepared,`B2SManifoldCurveBoundaryRank),
    (annulus,`B2SInteriorManifoldRankTarget), (circle,`B2SInteriorManifoldCircleTube),
    (repair,`B2SInteriorManifoldRank), (consumer,`B2SInteriorManifoldRankConsumer),
    (shell,`B2SInteriorRank), (solver,`OpenHomotopyMain),
    (atlas,`B2SAtlasBridge), (atlasInterior,`B2SAtlasBridge),
    (radial,`B2SGeneralRadialBridge), (finite,`B2SAtlasDiskSelfFinite),
    (pairs,`B2SGeneralRadialSource), (supported,`B2SGeneralRadialSource),
    (shift,`B2SGeneralRadialShift), (sourceShift,`B2SFiniteSourceShift),
    (actualSelf,`ControlledSelfMain), (terminal,`B2S5OriginalDisk)]
  for (n, m) in pinned do
    let some idx := env.getModuleIdxFor? n | throwError "Missing exact declaration {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Wrong owner for {n}, expected {m}"
  for m in #[`B2SManifoldCircleTube, `B2SManifoldRank, `B2SManifoldRankConsumer,
      `B2SManifoldRankAudit] do
    if env.header.moduleNames.contains m then throwError "Unexpected old interior module {m}"
  for (n, deps) in #[(terminal, #[prepared, consumer]), (prepared, #[boundary, avoidance]),
      (repair, #[atlas, atlasInterior, shell, solver, circle]),
      (consumer, #[repair, radial]), (radial, #[finite, pairs]),
      (pairs, #[supported]), (supported, #[shift]), (shift, #[sourceShift]),
      (finite, #[actualSelf])] do
    let some (.thmInfo ci) := env.find? n | throwError "Missing proof term {n}"
    let direct := ci.value.getUsedConstants
    for dep in deps do
      unless direct.contains dep do throwError "Missing direct dependency {dep} in {n}"
  let modules := #[`B2SInteriorManifoldRankTarget, `B2SInteriorManifoldCircleTube,
    `B2SInteriorManifoldRank, `B2SInteriorManifoldRankConsumer, `B2S5OriginalDisk]
  let mut owned : Array Name := #[]
  for m in modules do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing owned module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty owned module {m}"
    owned := owned ++ names
    logInfo m!"B2S5_DISK_OWNED {m} {names.size}"
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing transitive constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial transitive constant {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Forbidden transitive axiom {n}"
        axioms := axioms.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v => for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  for (n, _) in pinned do
    unless seen.contains n do throwError "Missing transitive supplier {n}"
  for n in #[ns ++ `B2S5Extend, ns ++ `B2S5] do
    if seen.contains n then throwError "Unexpected extension dependency {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toArray}"
  logInfo "B2S5_DISK_LITERAL_TYPE_AND_SUPPLIERS_PASS"
  logInfo m!"B2S5_DISK_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
