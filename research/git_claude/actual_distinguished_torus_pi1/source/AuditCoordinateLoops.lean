import CoordinateLoops
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.DistinguishedTorus.coordinateLoopsTarget, `DistinguishedTorusTarget),
    (`Poincare4D.DistinguishedTorus.torusPi1ZeroTarget, `DistinguishedTorusTarget),
    (`Poincare4D.DistinguishedTorus.basedPi1ZeroTarget, `DistinguishedTorusTarget),
    (`Poincare4D.DistinguishedTorus.childTorEmbeddingTarget, `DistinguishedTorusTarget),
    (`Poincare4D.ThreeStageMeridian.childTor, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.lineLoop, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.child_lineLoop_null, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.child_lineLoop_null', `PushoffDisk),
    (`Poincare4D.ThreeStageMeridian.lemma41_meridian_filling, `MeridianDisk),
    (`Poincare4D.ThreeStageMeridian.lemma41_meridian_filling_target, `MeridianFillingTarget),
    (`Poincare4D.ThreeStageMeridian.ThreeStageLowSpineComplement, `ThreeStageMeridianTarget),
    (`Poincare4D.ThreeStageMeridian.secondCoreMeridian, `ThreeStageMeridian),
    (`Poincare4D.FiniteNormalPushOff.pushOff_eq_core_iff, `Poincare4D.FinitePushOffFibers),
    (`AddCircle.isCoveringMap_coe, `Mathlib.Topology.Covering.AddCircle),
    (`IsCoveringMap.liftPath, `Mathlib.Topology.Homotopy.Lifting)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`DistinguishedTorusTarget, `TorusAlgebraSplit, `CoordinateLoops]
  let required : Array Name := #[`Poincare4D.DistinguishedTorus.linePath_split,
    `Poincare4D.DistinguishedTorus.lineLoop_null_of_coords,
    `Poincare4D.DistinguishedTorus.zLoop_null_of_line,
    `Poincare4D.DistinguishedTorus.exists_circle_lift,
    `Poincare4D.DistinguishedTorus.loopPath_homotopic_line,
    `Poincare4D.DistinguishedTorus.torus_loops_null,
    `Poincare4D.DistinguishedTorus.free_iff_based,
    `Poincare4D.DistinguishedTorus.meridianTransport_zero,
    `Poincare4D.DistinguishedTorus.meridianTransport_one,
    `Poincare4D.DistinguishedTorus.faceCircle_one,
    `Poincare4D.DistinguishedTorus.wLoop_null_base,
    `Poincare4D.DistinguishedTorus.coordinateLoops_holds]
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
  let some cp1 := env.find? `Poincare4D.DistinguishedTorus.coordinateLoops_holds | throwError "Missing CP1"
  unless cp1.type == mkConst `Poincare4D.DistinguishedTorus.coordinateLoopsTarget do
    throwError "CP1 proof does not have the frozen target type"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "CP1_COORDINATE_LOOPS_PROVED_EXACT_FROZEN_TYPE"
  liftIO <| IO.println "DISTINGUISHED_TORUS_CP1_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.CoordinateLoopsAudit

open Poincare4D.ThreeStageMeridian
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

example : Poincare4D.DistinguishedTorus.coordinateLoopsTarget := Poincare4D.DistinguishedTorus.coordinateLoops_holds

/-- Exact raw consumer of CP1. In the actual quotient, the two coordinate circles of the actual child face-B
torus (raw local patch points `(normalRadius • α φ, faceRadius • β)` and `(normalRadius • α, faceRadius • β φ)`)
are each contracted to a point by an actual homotopy of loops staying in `threeStagePrefix \ lowSpine`. -/
theorem exact_raw_coordinate_loops (T : LevelTree) (hT : Poincare4D.CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (α β : Circle) :
    (∃ H : C(unitInterval × DifferentialGeometry.Topology.loopCircle, BlockUnion T),
      (∀ p, H p ∈ threeStagePrefix T \ lowSpine T) ∧
      (∀ θ, H (0, θ) = blockIn T 1 v (Poincare4D.FiniteKinkPlumbing.localInclusion (T.sign 1 v) j
        (circlePatch (T.sign 1 v j)
          (α * Poincare4D.FiniteOuterTorusTwist.phaseCoordinate θ ^ (1 : ℤ),
           β * Poincare4D.FiniteOuterTorusTwist.phaseCoordinate θ ^ (0 : ℤ))))) ∧ ∃ x, ∀ θ, H (1, θ) = x) ∧
    (∃ H : C(unitInterval × DifferentialGeometry.Topology.loopCircle, BlockUnion T),
      (∀ p, H p ∈ threeStagePrefix T \ lowSpine T) ∧
      (∀ θ, H (0, θ) = blockIn T 1 v (Poincare4D.FiniteKinkPlumbing.localInclusion (T.sign 1 v) j
        (circlePatch (T.sign 1 v j)
          (α * Poincare4D.FiniteOuterTorusTwist.phaseCoordinate θ ^ (0 : ℤ),
           β * Poincare4D.FiniteOuterTorusTwist.phaseCoordinate θ ^ (1 : ℤ))))) ∧ ∃ x, ∀ θ, H (1, θ) = x) := by
  obtain ⟨⟨x, ⟨F⟩⟩, ⟨y, ⟨G⟩⟩⟩ := Poincare4D.DistinguishedTorus.coordinateLoops_holds T hT v j α β
  exact ⟨⟨⟨fun p => (F p).val, continuous_subtype_val.comp F.continuous⟩, fun p => (F p).2,
      fun θ => congrArg Subtype.val (F.apply_zero θ), x.val, fun θ => congrArg Subtype.val (F.apply_one θ)⟩,
    ⟨⟨fun p => (G p).val, continuous_subtype_val.comp G.continuous⟩, fun p => (G p).2,
      fun θ => congrArg Subtype.val (G.apply_zero θ), y.val, fun θ => congrArg Subtype.val (G.apply_one θ)⟩⟩

end Poincare4D.CoordinateLoopsAudit

#print axioms Poincare4D.DistinguishedTorus.coordinateLoops_holds
#print axioms Poincare4D.CoordinateLoopsAudit.exact_raw_coordinate_loops
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.CoordinateLoopsAudit.exact_raw_coordinate_loops
  let some ci := env.find? n | throwError "Missing exact raw CP1 consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw CP1 consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "COORDINATE_LOOPS_EXACT_RAW_CONSUMER_PASS"
