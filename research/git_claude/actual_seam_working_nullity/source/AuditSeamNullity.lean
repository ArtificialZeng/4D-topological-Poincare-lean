import SeamNullity
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.ActualSeamAtlasNullityDispatch.pushOffInteriorTarget, `SeamNullityTarget),
    (`Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoContractionInSeamTarget, `SeamNullityTarget),
    (`Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoRadial, `SeamNullityTarget),
    (`Poincare4D.ActualSeamAtlasNullityDispatch.originalMarkedCutNullityGoal, `SeamNullityTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.saSet, `SeamAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.saFamily, `SeamAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.seam_mem_saSet, `SeamAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.seamAtlas_holds, `SeamAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.blockInterior, `SmoothAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.outsideInclusion_interior_iff, `BlockAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.localInclusion_interior_iff, `BlockAtlas),
    (`Poincare4D.ThreeStageMeridian.depthTwoLoop, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.depthTwoLoop_null, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.depthTwoMark, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.shrinkSource, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.shrinkNormal, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.depth2_mem, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.longitudeNormal, `TransportTarget),
    (`Poincare4D.ThreeStageMeridian.meridianRadius, `ThreeStageMeridianTarget),
    (`Poincare4D.ThreeStageMeridian.threeStagePrefix, `ThreeStageMeridianTarget),
    (`Poincare4D.FiniteNormalPushOff.jointPush, `Poincare4D.FiniteNormalPushOff),
    (`Poincare4D.FiniteNormalPushOff.pushOff_on_outerPiece, `Poincare4D.FiniteNormalPushOff),
    (`Poincare4D.FiniteNormalPushOff.pushOff_on_holePiece, `Poincare4D.FiniteNormalPushOff),
    (`Poincare4D.FiniteNormalPushOff.pushOff_outerCircle, `Poincare4D.FiniteNormalPushOff),
    (`Poincare4D.GlobalPlumbingPushOff.localSheet_realization, `Poincare4D.GlobalPlumbingPushOff),
    (`Poincare4D.FiniteCorrectedOuterMark.markingTwist, `Poincare4D.FiniteCorrectedOuterMark),
    (`Poincare4D.FiniteCorrectedOuterMark.markingTwist_norm, `Poincare4D.FiniteCorrectedOuterMark),
    (`Poincare4D.FiniteCorrectedOuterMark.correctedMark, `Poincare4D.FiniteCorrectedOuterMark),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockUnion,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SeamNullityTarget, `SeamNullity]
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
        let used := match ci with
          | .thmInfo v => v.value.getUsedConstants
          | .defnInfo v => v.value.getUsedConstants
          | _ => #[]
        if used.contains `Poincare4D.ThreeStageMeridian.depthTwoLoop_null then
          throwError "{n} consumes the old complement-valued null homotopy depthTwoLoop_null"
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        counts := counts.insert modName (counts.getD modName 0+1)
        count := count+1
  for (p, t) in #[(`Poincare4D.ActualSeamAtlasNullityDispatch.pushOffInterior_holds,
      `Poincare4D.ActualSeamAtlasNullityDispatch.pushOffInteriorTarget),
      (`Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoContractionInSeam_holds,
        `Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoContractionInSeamTarget)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "{p} does not have the frozen target type {t}"
  let usedBy (n : Name) : CommandElabM (Array Name) := do
    match env.find? n with
    | some (.thmInfo v) => pure v.value.getUsedConstants
    | some (.defnInfo v) => pure v.value.getUsedConstants
    | _ => throwError "Missing proof body {n}"
  for (p, c) in #[
      (`Poincare4D.ActualSeamAtlasNullityDispatch.pushOffInterior_holds,
        `Poincare4D.FiniteNormalPushOff.pushOff_on_outerPiece),
      (`Poincare4D.ActualSeamAtlasNullityDispatch.pushOffInterior_holds,
        `Poincare4D.FiniteNormalPushOff.pushOff_on_holePiece),
      (`Poincare4D.ActualSeamAtlasNullityDispatch.pushOffInterior_holds,
        `Poincare4D.ThreeStageSmoothAtlas.outsideInclusion_interior_iff),
      (`Poincare4D.ActualSeamAtlasNullityDispatch.pushOffInterior_holds,
        `Poincare4D.ThreeStageSmoothAtlas.localInclusion_interior_iff),
      (`Poincare4D.ActualSeamAtlasNullityDispatch.pushOffInterior_holds,
        `Poincare4D.GlobalPlumbingPushOff.localSheet_realization),
      (`Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoRadial_zero,
        `Poincare4D.FiniteNormalPushOff.pushOff_outerCircle),
      (`Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoMark_normal_lt,
        `Poincare4D.FiniteCorrectedOuterMark.markingTwist_norm),
      (`Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoRadial_interior,
        `Poincare4D.ActualSeamAtlasNullityDispatch.pushOffInterior_holds),
      (`Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoRadial_mem_saSet,
        `Poincare4D.ThreeStageSmoothAtlas.seam_mem_saSet),
      (`Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoRadial_mem_saSet,
        `Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoRadial_interior),
      (`Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoRadial_mem_saSet,
        `Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoRadial_zero),
      (`Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoRadial_mem,
        `Poincare4D.ThreeStageMeridian.depth2_mem),
      (`Poincare4D.ActualSeamAtlasNullityDispatch.continuous_depthTwoRadial,
        `Poincare4D.ThreeStageMeridian.continuous_shrinkSource),
      (`Poincare4D.ActualSeamAtlasNullityDispatch.continuous_depthTwoRadial,
        `Poincare4D.ThreeStageMeridian.continuous_shrinkNormal),
      (`Poincare4D.ActualSeamAtlasNullityDispatch.continuous_depthTwoRadial,
        `Poincare4D.ThreeStageMeridian.continuous_depthTwoMark),
      (`Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoContractionInSeam_holds,
        `Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoRadial_mem_saSet),
      (`Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoContractionInSeam_holds,
        `Poincare4D.ActualSeamAtlasNullityDispatch.continuous_depthTwoRadial),
      (`Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoContractionInSeam_holds,
        `Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoRadial_one)] do
    unless (← usedBy p).contains c do throwError "{p} does not consume {c}"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "PUSHOFF_INTERIOR_AND_DEPTH_TWO_CONTRACTION_IN_SEAM_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "ORIGINAL_MARKED_CUT_NULLITY_AND_NATIVE_CUT_NULLITY_GOALS_OPEN_NOT_CLAIMED"
  liftIO <| IO.println "SEAM_NULLITY_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualSeamNullityAudit

open scoped Manifold ContDiff
open unitInterval
open Poincare4D.ThreeStageSmoothAtlas
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open Poincare4D.ThreeStageMeridian (ThreeStageLowSpineComplement)

/-- **Exact raw consumer of Leaf 1.** For the ORIGINAL `jointPush`, strictly inside the source disk and the normal disk,
the value is off the ORIGINAL boundary set of the block. -/
theorem exact_raw_pushOff_interior (n : ℕ) (sign : Fin n → Bool) (x : Poincare4D.FiniteKinkCore.SourceDisk n)
    (w : Poincare4D.GlobalPlumbingPushOff.NormalDisk)
    (hx : ‖(x : Poincare4D.GlobalSelfPlumbing.Plane)‖ < Poincare4D.FiniteKinkPorts.outerRadius n)
    (hw : ‖(w : Poincare4D.GlobalSelfPlumbing.Plane)‖ < Poincare4D.GlobalSelfPlumbing.normalRadius) :
    Poincare4D.FiniteNormalPushOff.jointPush sign (x, w) ∉ Poincare4D.FiniteKinkBoundary.boundarySet sign :=
  Poincare4D.ActualSeamAtlasNullityDispatch.pushOffInterior_holds n sign x w hx hw

/-- **Exact raw consumer of Leaf 2.** For the ORIGINAL `T`, depth-one `v` and depth-two child `u` of `v`: ONE open
`W` of the ORIGINAL complement carries a `C^∞` half-space atlas with every point interior. The ORIGINAL radial
push-off contraction of the child generator longitude is a continuous map into that SAME `W`, with:
- the literal `jointPush ∘ (shrinkSource, shrinkNormal)` formula at every time;
- at time zero, the ORIGINAL corrected longitude
  `outerMark (markingTwist (circleCoordinate.symm (faceTheta + θ), longitudeNormal))`;
- a constant endpoint at time one. -/
theorem exact_raw_depth_two_contraction (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
    (v : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 1) (u : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 2)
    (hu : (T.children 1 u).1 = v) :
    ∃ W : Set (ThreeStageLowSpineComplement T), IsOpen W ∧
      (∃ A : ChartedSpace (EuclideanHalfSpace 4) W,
        @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ W _ A ∧
        ∀ x : W, @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _ A x) ∧
      ∃ F : C(I × DifferentialGeometry.Topology.loopCircle, W),
        (∀ p : I × DifferentialGeometry.Topology.loopCircle,
          (((F p : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
            blockIn T 2 u (Poincare4D.FiniteNormalPushOff.jointPush (T.sign 2 u)
              (Poincare4D.ThreeStageMeridian.shrinkSource _ p.1
                ⟨((Poincare4D.ThreeStageMeridian.depthTwoMark T u p.2).1 : Poincare4D.GlobalSelfPlumbing.Plane),
                  Metric.sphere_subset_closedBall (Poincare4D.ThreeStageMeridian.depthTwoMark T u p.2).1.2⟩,
               Poincare4D.ThreeStageMeridian.shrinkNormal p.1 (Poincare4D.ThreeStageMeridian.depthTwoMark T u p.2).2))) ∧
        (∀ θ : DifferentialGeometry.Topology.loopCircle,
          (((F (0, θ) : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
            blockIn T 2 u (Poincare4D.FiniteKinkPlumbing.outerMark (T.sign 2 u)
              (Poincare4D.FiniteCorrectedOuterMark.markingTwist (T.sign 2 u)
                ((Poincare4D.FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 u)).symm
                  (Poincare4D.ThreeStageMeridian.faceTheta (T.sign 1 (T.children 1 u).1 (T.children 1 u).2) + θ),
                  Poincare4D.ThreeStageMeridian.longitudeNormal)))) ∧
        ∀ θ : DifferentialGeometry.Topology.loopCircle, F (1, θ) = F (1, 0) := by
  obtain ⟨-, F, hF, h0, h1⟩ := Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoContractionInSeam_holds T v u hu
  exact ⟨saSet T v, isOpen_saSet T v, ⟨lChartedSpace (saFamily T v), lIsManifold (saFamily T v),
    lIsInteriorPoint (saFamily T v)⟩, F, hF, h0, h1⟩

end Poincare4D.ActualSeamNullityAudit

#print axioms Poincare4D.ActualSeamAtlasNullityDispatch.pushOffInterior_holds
#print axioms Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoContractionInSeam_holds
#print axioms Poincare4D.ActualSeamNullityAudit.exact_raw_pushOff_interior
#print axioms Poincare4D.ActualSeamNullityAudit.exact_raw_depth_two_contraction
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for (n, p) in #[(`Poincare4D.ActualSeamNullityAudit.exact_raw_pushOff_interior,
      `Poincare4D.ActualSeamAtlasNullityDispatch.pushOffInterior_holds),
      (`Poincare4D.ActualSeamNullityAudit.exact_raw_depth_two_contraction,
        `Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoContractionInSeam_holds),
      (`Poincare4D.ActualSeamNullityAudit.exact_raw_depth_two_contraction, `Poincare4D.ThreeStageSmoothAtlas.saFamily)] do
    let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Invalid exact raw consumer {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
    match ci with
    | .thmInfo v =>
      unless v.value.getUsedConstants.contains p do throwError "Consumer {n} does not consume {p}"
    | _ => throwError "Consumer {n} is not a theorem"
  liftIO <| IO.println "SEAM_NULLITY_EXACT_RAW_CONSUMERS_PASS"
