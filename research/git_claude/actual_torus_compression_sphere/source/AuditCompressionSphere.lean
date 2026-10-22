import ChartReadout
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.CompressionSphere.IsCompressionSphere, `CompressionSphereTarget),
    (`Poincare4D.CompressionSphere.genericCompressionTarget, `CompressionSphereTarget),
    (`Poincare4D.CompressionSphere.genericFromNullTarget, `CompressionSphereTarget),
    (`Poincare4D.CompressionSphere.actualCompressionTarget, `CompressionSphereTarget),
    (`Poincare4D.TorusNeighborhood.innerTorPoint, `TorusNeighborhoodTarget),
    (`Poincare4D.TorusNeighborhood.innerPi1Zero_holds, `SurgeryInput),
    (`Poincare4D.TorusNeighborhood.collarPoint_injective, `TorusCollar),
    (`Poincare4D.TorusNeighborhood.innerChart_holds, `InnerChart),
    (`Poincare4D.ThreeStageMeridian.ThreeStageLowSpineComplement, `ThreeStageMeridianTarget),
    (`DifferentialGeometry.Topology.exists_continuous_closedBall_of_nullhomotopic,
      `DifferentialGeometry.Topology.Homotopy.SphereFilling),
    (`DifferentialGeometry.Topology.CellBoundary, `DifferentialGeometry.Topology.Attachment.Defs)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CompressionSphereTarget, `CompressionSphere, `ActualCompression, `ChartReadout]
  let required : Array Name := #[`Poincare4D.CompressionSphere.compressionSphere,
    `Poincare4D.CompressionSphere.capCoord_seam, `Poincare4D.CompressionSphere.cylPhase_seam,
    `Poincare4D.CompressionSphere.seam_value, `Poincare4D.CompressionSphere.cylinder_cover,
    `Poincare4D.CompressionSphere.genericCompression_holds, `Poincare4D.CompressionSphere.genericFromNull_holds,
    `Poincare4D.CompressionSphere.cutLoop_null, `Poincare4D.CompressionSphere.cylinder_injective,
    `Poincare4D.CompressionSphere.actualCompression_holds,
    `Poincare4D.CompressionSphere.cylinder_chart_readout]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[idx.toNat]!
      if owned.contains modName then
        if ci.isAxiom then throwError "Owned axiom: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        counts := counts.insert modName (counts.getD modName 0+1)
        count := count+1
  for n in required do
    unless env.contains n do throwError "Missing required proof: {n}"
  for (p, t) in #[(`Poincare4D.CompressionSphere.genericCompression_holds, `Poincare4D.CompressionSphere.genericCompressionTarget),
      (`Poincare4D.CompressionSphere.genericFromNull_holds, `Poincare4D.CompressionSphere.genericFromNullTarget),
      (`Poincare4D.CompressionSphere.actualCompression_holds, `Poincare4D.CompressionSphere.actualCompressionTarget)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "{p} does not have the frozen target type {t}"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "GENERIC_AND_ACTUAL_COMPRESSION_SPHERE_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "TORUS_COMPRESSION_SPHERE_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.CompressionSphereAudit

open Poincare4D.CompressionSphere
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- Exact raw consumer of CP2. In the actual quotient, for the original `T`, `v`, `j` and every cut angle `β`,
there are an actual continuous cap of the closed unit disk and an actual continuous map of the standard
sphere `CellBoundary 3`, both with values in `threeStagePrefix \ lowSpine`. Together they satisfy the exact
cylinder/cap/seam/pole equations against the raw interior-torus points `innerTorPoint T v j`. The open
cylinder is mapped injectively. -/
theorem exact_raw_compression_sphere (T : LevelTree) (hT : Poincare4D.CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (β : Circle) :
    ∃ F : C(Metric.closedBall (0 : ℂ) 1, BlockUnion T), ∃ S : C(DifferentialGeometry.Topology.CellBoundary 3, BlockUnion T),
      (∀ z, F z ∈ Poincare4D.ThreeStageMeridian.threeStagePrefix T \ Poincare4D.ThreeStageMeridian.lowSpine T) ∧
      (∀ p, S p ∈ Poincare4D.ThreeStageMeridian.threeStagePrefix T \ Poincare4D.ThreeStageMeridian.lowSpine T) ∧
      IsCompressionSphere (Poincare4D.TorusNeighborhood.innerTorPoint T v j) β F S ∧
      ∀ p q, |sh p| < 1 / 2 → |sh q| < 1 / 2 → S p = S q → p = q := by
  obtain ⟨F, S, hS, hinj⟩ := actualCompression_holds T hT v j β
  exact ⟨⟨fun z => (F z).val, continuous_subtype_val.comp F.continuous⟩,
    ⟨fun p => (S p).val, continuous_subtype_val.comp S.continuous⟩, fun z => (F z).2, fun p => (S p).2, hS,
    fun p q hp hq h => hinj p q hp hq (Subtype.ext h)⟩

end Poincare4D.CompressionSphereAudit

#print axioms Poincare4D.CompressionSphere.genericCompression_holds
#print axioms Poincare4D.CompressionSphere.genericFromNull_holds
#print axioms Poincare4D.CompressionSphere.actualCompression_holds
#print axioms Poincare4D.CompressionSphereAudit.exact_raw_compression_sphere
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.CompressionSphereAudit.exact_raw_compression_sphere
  let some ci := env.find? n | throwError "Missing exact raw compression consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw compression consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "COMPRESSION_SPHERE_EXACT_RAW_CONSUMER_PASS"
