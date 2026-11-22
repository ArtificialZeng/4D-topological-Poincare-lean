import I3CAudit2
import I3CDiskGeneralPosition
import DGPWitness
import DGPI5BoundaryWitness
import DGPHalfFaceObstruction
import DGPNullAvoidance
import GPLGlobalResult
import Lean

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

example (R : OriginalRealization U) : AdmittedExchangeRoutingLeaf R → i3GeometryW R :=
  i3GeometryW_of_exchangeRouting R

example : DGP.DiskGeneralPosition U := DGP.diskGeneralPosition_holds

example : MarkedRelativeGeneralPosition U := markedRelativeGeneralPosition_holds
example : AdmittedInteriorGeneralPosition U := admittedInteriorGeneralPosition_holds

example : DGP.I5GeneratorCollarLeaf U → I5C.TransverseDiskApproximationLeaf U :=
  transverseDiskApproximationLeaf_of_generatorCollars

#check DGP.modelAdmittedDisk_crosses_at_i
#check DGP.modelI5BoundaryPacket_assembles
#check DGP.coordinate_disk_annuli_disjoint

example : DGP.I5GeneratorBoundaryPacketLeaf U → I5C.TransverseDiskApproximationLeaf U :=
  DGP.transverseDiskApproximationLeaf_of_boundaryPackets
#check Poincare4D.GPL.Global.globalDiskTransversality_holds

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owners : Array (Name × Name) := #[
    (``i3GeometryW, `H1HandleTargetR2),
    (``DGP.DiskGeneralPosition, `DGPStatements),
    (``DGP.I5GeneratorCollarLeaf, `DGPStatements),
    (``I5C.TransverseDiskApproximationLeaf, `I5CStatements),
    (``DGP.modelAdmittedDisk_crosses_at_i, `DGPWitness),
    (``DGP.diskGeneralPosition_holds, `DGPConclusion),
    (``DGP.relative_disk_general_position_complex, `DGPComplex),
    (``DGP.embed_smooth_complex_disk_family, `DGPFamilyEmbedding),
    (``DGP.embed_compact_region_by_finite_charts, `DGPAtlasEmbedding),
    (``DGP.embed_patch_without_new_collisions, `DGPNativeAvoidance),
    (``DGP.smooth_admitted_complex_disk, `DGPAtlasSmoothing),
    (``DGP.regularize_embedded_complex_family, `DGPFamilyRegular),
    (``DGP.regularize_embedded_complex_disk, `DGPRegularizeDisk),
    (``DGP.markedRelativeGeneralPosition_of_diskGeneralPosition, `DGPMarked),
    (``DGP.admittedInteriorGeneralPosition_of_diskGeneralPosition, `DGPInterior),
    (``DGP.transverseDiskApproximationLeaf_of_diskGeneralPosition, `DGPI5),
    (``i3GeometryW_of_exchangeRouting, `I3CDiskGeneralPosition),
    (``DGP.I5GeneratorBoundaryPacketLeaf, `DGPI5CollarAssembly),
    (``DGP.modelI5CollaredGenerators, `DGPI5Witness),
    (``DGP.modelI5BoundaryPacket_assembles, `DGPI5BoundaryWitness),
    (``DGP.coordinate_disks_must_intersect, `DGPHalfFaceObstruction)]
  for (n, m) in owners do
    let some i := env.getModuleIdxFor? n | throwError "Declaration has no owner: {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Unexpected owner for {n}"
  let arcs : Array (Name × Array Name) := #[
    (``i3GeometryW_of_exchangeRouting, #[``i3GeometryW_of_remaining_three_leaves,
      ``markedRelativeGeneralPosition_holds, ``admittedInteriorGeneralPosition_holds]),
    (``markedRelativeGeneralPosition_holds, #[``DGP.diskGeneralPosition_holds,
      ``DGP.markedRelativeGeneralPosition_of_diskGeneralPosition]),
    (``admittedInteriorGeneralPosition_holds, #[``DGP.diskGeneralPosition_holds,
      ``DGP.admittedInteriorGeneralPosition_of_diskGeneralPosition]),
    (``transverseDiskApproximationLeaf_of_generatorCollars, #[``DGP.diskGeneralPosition_holds,
      ``DGP.transverseDiskApproximationLeaf_of_diskGeneralPosition]),
    (``DGP.diskGeneralPosition_holds, #[``DGP.relative_disk_general_position_complex,
      ``DGP.AdmittedDisk.reparametrize, ``DGP.RelativeDiskResult.undoReparametrize]),
    (``DGP.relative_disk_general_position_complex, #[``DGP.smooth_admitted_complex_disk,
      ``DGP.embed_smooth_complex_disk_family, ``DGP.regularize_embedded_complex_family,
      ``DGP.shell_jets_from_admission]),
    (``DGP.embed_smooth_complex_disk_family, #[``DGP.embed_compact_region_by_finite_charts]),
    (``DGP.embed_compact_region_by_finite_charts, #[``DGP.embed_patch_without_new_collisions]),
    (``DGP.embed_patch_without_new_collisions, #[``DGP.small_chart_perturbation_of_closed_reads]),
    (``DGP.small_chart_perturbation_of_closed_reads, #[``DGP.exists_small_good_triple_on]),
    (``DGP.regularize_embedded_complex_family, #[``DGP.regularize_embedded_complex_disk]),
    (``DGP.regularize_embedded_complex_disk, #[``DGP.embedded_disk_stable_under_smooth_family,
      ``DGP.compact_native_level_window, ``exists_small_scalar_regularPerturb]),
    (``DGP.transverseDiskApproximationLeaf_of_boundaryPackets,
      #[``DGP.collaredGenerators_of_boundaryPacket, ``transverseDiskApproximationLeaf_of_generatorCollars]),
    (``DGP.collaredGenerators_of_boundaryPacket, #[``DGP.attach_shell_to_filling]),
    (``DGP.modelI5BoundaryPacket_assembles, #[``DGP.modelI5BoundaryPacket,
      ``DGP.collaredGenerators_of_boundaryPacket]),
    (``DGP.coordinate_disks_must_intersect,
      #[``DifferentialGeometry.Topology.FixedPoint.exists_fixedPoint_closedBall_of_continuous])]
  for (n, deps) in arcs do
    let some v := (env.find? n).bind (·.value? (allowOpaque := true))
      | throwError "Missing proof body for {n}"
    for d in deps do
      unless v.getUsedConstants.contains d do
        throwError "Missing proof dependency {n} → {d}"

  let mut roots : Array Name := #[]
  for m in #[`DGPStatements, `DGPBasic, `DGPInterior, `DGPMarked, `DGPI5,
    `I3CSharedDGP, `DGPWitness, `DGPMotion, `DGPChartSmoothing, `DGPAtlasSmoothing,
    `DGPJetStability, `DGPNativeStability, `DGPCompactCompare, `DGPEmbeddedStability,
    `DGPNullAvoidance, `DGPBadParameters, `DGPChartAvoidance, `DGPChartFamily, `DGPFamilyUse,
    `DGPNativeAvoidance, `DGPAtlasEmbedding, `DGPFamilyEmbedding, `DGPLevelWindow,
    `DGPLevelFamily, `DGPRegularizeDisk, `DGPFamilyRegular, `DGPShellJets, `DGPComplex,
    `DGPReparametrize, `DGPConclusion, `I3CDiskGeneralPosition,
    `DGPAttachFill, `DGPI5CollarAssembly, `DGPI5Witness, `DGPI5BoundaryWitness, `DGPHalfFaceObstruction] do
    let some i := env.getModuleIdx? m | throwError "Missing owned module {m}"
    let some data := env.header.moduleData[i.toNat]? | throwError "Missing module data for {m}"
    unless !data.constNames.isEmpty do throwError "Empty module {m}"
    for n in data.constNames do
      let some c := env.find? n | throwError "Missing owned declaration {n}"
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some i.toNat do
        throwError "Unowned declaration {n} in {m}"
      if c.isAxiom || c.isUnsafe || c.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
      roots := roots.push n
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let runtime := #[
    (`Lean.Name.anonymous,`Lean.Name.anonymous._override),
    (`Lean.Name.str,`Lean.Name.str._override),
    (`Lean.Name.num,`Lean.Name.num._override),
    (`Lean.Name.casesOn,`Lean.Name.casesOn._override),
    (`Nat.repr,`Nat.reprFast),
    (`List.attachWith, Name.str (Name.str (Name.num `_private.Init.Data.List.Attach 0) "List") "attachWithImpl"),
    (`Array.foldlM,`Array.foldlMUnsafe)]
  let mut overrides : Array (Name × Name) := #[]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut pending := roots
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some c := env.find? n | throwError "Unresolved closure declaration {n}"
      if c.isUnsafe || c.isPartial then throwError "Rejected closure declaration {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let some i := env.getModuleIdxFor? n | throwError "Unowned implementation {n}"
        unless runtime.contains (n, impl) && env.header.moduleNames[i.toNat]!.toString.startsWith "Init." do
          throwError "Unexpected implementation override {n} → {impl}"
        overrides := overrides.push (n, impl)
      if c.isAxiom then
        unless allowed.contains n do throwError "Nonstandard axiom {n}"
        axioms := axioms.insert n
      let values := match c with
        | .thmInfo info => #[info.value]
        | .defnInfo info => #[info.value]
        | .opaqueInfo info => #[info.value]
        | .recInfo info => info.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match c with
        | .inductInfo info => info.all ++ info.ctors
        | .ctorInfo info => [info.induct]
        | .recInfo info => info.all ++ info.rules.map RecursorRule.ctor
        | _ => []
      for d in structural do
        unless seen.contains d do pending := pending.push d
      for e in values.push c.type do
        for d in e.getUsedConstants do
          unless seen.contains d do pending := pending.push d
  for (n, impl) in overrides do
    if seen.contains impl then throwError "Runtime override {impl} in proof closure of {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  logInfo m!"I3C shared disk general-position audit passed; owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms DGP.diskGeneralPosition_holds
#print axioms DGP.modelAdmittedDisk_crosses_at_i
#print axioms markedRelativeGeneralPosition_holds
#print axioms admittedInteriorGeneralPosition_holds
#print axioms i3GeometryW_of_exchangeRouting
#print axioms transverseDiskApproximationLeaf_of_generatorCollars
#print axioms DGP.transverseDiskApproximationLeaf_of_boundaryPackets
#print axioms DGP.coordinate_disks_must_intersect

end Poincare4D.H1.Handle.I3C
