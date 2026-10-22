import HalfCollar
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.ThreeStageSmoothAtlas.localArcHalfCollarTarget, `HalfCollarTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.collarReal, `HalfCollarTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.collarInv, `HalfCollarTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.smoothGraph, `HalfCollarTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.smoothWeight, `HalfCollarTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.seamAtlasTarget, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.outsideSeamAtlasTarget, `OutsideSeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.actualSmoothAtlasTarget, `SmoothAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.seamDelta, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.blockInterior, `SmoothAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.localInclusion_interior_iff, `BlockAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.realization_symm, `KinkCharts),
    (`Poincare4D.ThreeStageSmoothAtlas.realization_localPorts, `KinkCharts),
    (`Poincare4D.ThreeStageSmoothAtlas.seamRadius_lt, `SeamJacobian),
    (`Poincare4D.BoundaryLocalFlowbox.graph, `Poincare4D.BoundaryLocalFlowbox),
    (`Poincare4D.BoundaryPeriodicLocal.weight, `Poincare4D.BoundaryPeriodicLocal),
    (`Poincare4D.BoundaryPeriodicLocal.negativeBaseMap, `Poincare4D.BoundaryPeriodicLocal),
    (`Poincare4D.BoundaryPeriodicLocal.angleMap, `Poincare4D.BoundaryPeriodicLocal),
    (`Poincare4D.BoundaryPeriodicLocal.polarMap, `Poincare4D.BoundaryPeriodicLocal),
    (`Poincare4D.BoundaryPeriodicLocal.localCoordinates, `Poincare4D.BoundaryPeriodicLocal),
    (`Poincare4D.BoundaryPeriodicLocal.sigma_mem_of_between, `Poincare4D.BoundaryPeriodicLocal),
    (`Poincare4D.LocalPlumbingBoundary.firstRadius, `Poincare4D.LocalPlumbingBoundary),
    (`Poincare4D.LocalPlumbingBoundary.secondRadius, `Poincare4D.LocalPlumbingBoundary),
    (`Poincare4D.BoundaryPeriodicFamily.periodicFamily, `Poincare4D.BoundaryPeriodicFamily),
    (`Poincare4D.BoundaryPeriodicFamily.localFamily, `Poincare4D.BoundaryPeriodicFamily),
    (`Poincare4D.ParametricCirclePasting.closedPath, `Poincare4D.ParametricCirclePasting),
    (`Poincare4D.ExplicitProtectedTube.tube_apply, `Poincare4D.ExplicitProtectedTube),
    (`Poincare4D.ExplicitFiniteGeneratorTubes.coordinateLift_spec, `Poincare4D.ExplicitFiniteGeneratorTubes),
    (`Poincare4D.FiniteKinkGeneratorTubes.oldMap_local, `Poincare4D.FiniteCommonGeneratorBlocks),
    (`Poincare4D.FiniteKinkGeneratorTubes.actualMap_local, `Poincare4D.FiniteCommonGeneratorBlocks),
    (`Poincare4D.CoreFramedTubeBridge.explicitAttachMap,
      `Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment),
    (`Poincare4D.AdjunctionOffTrace.isOpenEmbedding_cellAwayMap, `Poincare4D.AdjunctionOffTrace),
    (`Poincare4D.FiniteNormalGerms.localChart, `Poincare4D.FiniteNormalCharts),
    (`Poincare4D.GlobalPlumbingInteriorCharts.localSource, `Poincare4D.GlobalPlumbingInteriorCharts),
    (`Poincare4D.KinkyPlumbing.closedPlumbingHomeomorph, `Poincare4D.KinkyPlumbing),
    (`Poincare4D.FiniteKinkBoundary.boundarySet, `Poincare4D.FiniteKinkBoundaryDefs)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`HalfCollarTarget, `HalfCollarAlgebra, `HalfCollarFormula, `HalfCollar]
  let required : Array Name := #[`Poincare4D.ThreeStageSmoothAtlas.smoothGraph_zero,
    `Poincare4D.ThreeStageSmoothAtlas.smoothWeight_zero, `Poincare4D.ThreeStageSmoothAtlas.collarReal_zero,
    `Poincare4D.ThreeStageSmoothAtlas.collarRadialInv_radius, `Poincare4D.ThreeStageSmoothAtlas.collarRadius_radialInv,
    `Poincare4D.ThreeStageSmoothAtlas.collarReal_collarInv, `Poincare4D.ThreeStageSmoothAtlas.collarInv_collarReal,
    `Poincare4D.ThreeStageSmoothAtlas.periodicFamily_local, `Poincare4D.ThreeStageSmoothAtlas.localArcFormula,
    `Poincare4D.ThreeStageSmoothAtlas.cda_collarReal, `Poincare4D.ThreeStageSmoothAtlas.cda_collarInv,
    `Poincare4D.ThreeStageSmoothAtlas.centre_sigma, `Poincare4D.ThreeStageSmoothAtlas.isOpenEmbedding_halfCollar,
    `Poincare4D.ThreeStageSmoothAtlas.halfCollar_exists, `Poincare4D.ThreeStageSmoothAtlas.localArcHalfCollar_holds]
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
  let some ci := env.find? `Poincare4D.ThreeStageSmoothAtlas.localArcHalfCollar_holds | throwError "Missing proof"
  unless ci.type == mkConst `Poincare4D.ThreeStageSmoothAtlas.localArcHalfCollarTarget do
    throwError "localArcHalfCollar_holds does not have the frozen target type"
  let usedBy (n : Name) : CommandElabM (Array Name) := do
    match env.find? n with
    | some (.thmInfo v) => pure v.value.getUsedConstants
    | some (.defnInfo v) => pure v.value.getUsedConstants
    | _ => throwError "Missing proof body {n}"
  -- the depth-zero formula goes through the ORIGINAL construction; the regularizations reduce to the ORIGINAL
  -- nonsmooth loci; the open embedding is the ORIGINAL cell-away chart
  for (p, c) in #[
      (`Poincare4D.ThreeStageSmoothAtlas.localArcFormula, `Poincare4D.ExplicitFiniteGeneratorTubes.coordinateLift_spec),
      (`Poincare4D.ThreeStageSmoothAtlas.localArcFormula, `Poincare4D.FiniteKinkGeneratorTubes.oldMap_local),
      (`Poincare4D.ThreeStageSmoothAtlas.localArcFormula, `Poincare4D.FiniteKinkGeneratorTubes.actualMap_local),
      (`Poincare4D.ThreeStageSmoothAtlas.localArcFormula, `Poincare4D.ExplicitProtectedTube.tube_apply),
      (`Poincare4D.ThreeStageSmoothAtlas.localArcFormula, `Poincare4D.ThreeStageSmoothAtlas.periodicFamily_local),
      (`Poincare4D.ThreeStageSmoothAtlas.localArcFormula, `Poincare4D.ThreeStageSmoothAtlas.collarReal_zero),
      (`Poincare4D.ThreeStageSmoothAtlas.periodicFamily_local,
        `Poincare4D.BoundaryPeriodicFamily.periodicFamily_interval),
      (`Poincare4D.ThreeStageSmoothAtlas.smoothGraph_zero, `Poincare4D.BoundaryLocalFlowbox.graph),
      (`Poincare4D.ThreeStageSmoothAtlas.smoothWeight_zero, `Poincare4D.BoundaryPeriodicLocal.weight),
      (`Poincare4D.ThreeStageSmoothAtlas.collarRadius1_zero, `Poincare4D.LocalPlumbingBoundary.firstRadius),
      (`Poincare4D.ThreeStageSmoothAtlas.collarRadius2_zero, `Poincare4D.LocalPlumbingBoundary.secondRadius),
      (`Poincare4D.ThreeStageSmoothAtlas.centre_sigma, `Poincare4D.BoundaryLocalFlowbox.graph_middle),
      (`Poincare4D.ThreeStageSmoothAtlas.isOpenEmbedding_halfCollar,
        `Poincare4D.AdjunctionOffTrace.isOpenEmbedding_cellAwayMap),
      (`Poincare4D.ThreeStageSmoothAtlas.halfCollar_exists, `Poincare4D.ThreeStageSmoothAtlas.localArcFormula),
      (`Poincare4D.ThreeStageSmoothAtlas.halfCollar_exists,
        `Poincare4D.ThreeStageSmoothAtlas.localInclusion_interior_iff),
      (`Poincare4D.ThreeStageSmoothAtlas.halfCollar_exists, `Poincare4D.ThreeStageSmoothAtlas.cda_collarInv),
      (`Poincare4D.ThreeStageSmoothAtlas.halfCollar_exists, `Poincare4D.ThreeStageSmoothAtlas.centre_sigma),
      (`Poincare4D.ThreeStageSmoothAtlas.localArcHalfCollar_holds,
        `Poincare4D.ThreeStageSmoothAtlas.halfCollar_exists)] do
    unless (← usedBy p).contains c do throwError "{p} does not consume {c}"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "LOCAL_ARC_HALF_COLLAR_PROVED_EXACT_FROZEN_TYPE"
  liftIO <| IO.println "JUNCTIONS_CROSSING_CHART_SEAM_ATLAS_NULLITY_MAIN_TARGET_OPEN_NOT_CLAIMED"
  liftIO <| IO.println "HALF_COLLAR_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ThreeStageSmoothAtlasAudit

open scoped ContDiff
open Poincare4D.ThreeStageSmoothAtlas

/-- **Exact raw consumer.** It is stated over ORIGINAL data only: `T`, `w`, a centre with `0 < τ₀ < 1/2` and
`‖ζ₀‖` below the ORIGINAL attaching radius. It gives an open half-collar `C` into the ORIGINAL parent block, such
that:
- at depth zero, `C` is the ORIGINAL `explicitAttachMap`, with the same `τ` and normal `(normalRadius/δ)·ζ`;
- the physical boundary points of the image are exactly the depth-zero points;
- at positive depth, `C` is the ORIGINAL CP3 `localChart` at `F p`, where `F` is `C^∞` with open image and `C^∞` left
  inverse `G`. That is, the positive-depth collar is a smooth chart compatible with CP3. -/
theorem exact_raw_half_collar (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
    (w : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 2) (τ₀ : ℝ) (ζ₀ : ℂ)
    (hτ : 0 < τ₀ ∧ τ₀ < 1 / 2)
    (hζ : ‖ζ₀‖ < ExplicitFiniteGeneratorTubes.radius (T.sign 1 (T.children 1 w).1) (T.children 1 w).2) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ V : Set (ℝ × ℂ), IsOpen V ∧ (τ₀, ζ₀) ∈ V ∧
      ∃ C : (V ×ˢ Set.Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)) →
          Poincare4D.FiniteKinkPlumbing.Space (T.sign 1 (T.children 1 w).1),
        Topology.IsOpenEmbedding C ∧
        (∀ p : (V ×ˢ Set.Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)), (p : (ℝ × ℂ) × ℝ).2 = 0 →
          ∃ a : Poincare4D.FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
            a.1 = (Poincare4D.FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
              (((p : (ℝ × ℂ) × ℝ).1.1 : ℝ) : DifferentialGeometry.Topology.loopCircle) ∧
            (a.2 : ℂ) = (Poincare4D.GlobalSelfPlumbing.normalRadius /
              ExplicitFiniteGeneratorTubes.radius (T.sign 1 (T.children 1 w).1) (T.children 1 w).2) •
                (p : (ℝ × ℂ) × ℝ).1.2 ∧
            C p = Poincare4D.CoreFramedTubeBridge.explicitAttachMap (T.sign 1 (T.children 1 w).1)
              (fun _ => T.kinkCount 2 w) (T.children 1 w).2 a) ∧
        (∀ p : (V ×ˢ Set.Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)),
          C p ∈ Poincare4D.FiniteKinkBoundary.boundarySet (T.sign 1 (T.children 1 w).1) ↔ (p : (ℝ × ℂ) × ℝ).2 = 0) ∧
        ∃ F : (ℝ × ℂ) × ℝ → Poincare4D.GlobalSelfPlumbing.Ambient,
        ∃ G : Poincare4D.GlobalSelfPlumbing.Ambient → (ℝ × ℂ) × ℝ,
          ContDiffOn ℝ ∞ F (V ×ˢ Set.Ioo (0 : ℝ) ε) ∧ IsOpen (F '' (V ×ˢ Set.Ioo (0 : ℝ) ε)) ∧
          ContDiffOn ℝ ∞ G (F '' (V ×ˢ Set.Ioo (0 : ℝ) ε)) ∧ (∀ p ∈ V ×ˢ Set.Ioo (0 : ℝ) ε, G (F p) = p) ∧
          ∀ p : (V ×ˢ Set.Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)), 0 < (p : (ℝ × ℂ) × ℝ).2 →
            ∃ h : F p ∈ Poincare4D.GlobalPlumbingInteriorCharts.localSource,
              C p = Poincare4D.FiniteNormalGerms.localChart (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 ⟨_, h⟩ := by
  obtain ⟨ε, hε, V, hV, hV0, -, c₁, c₂, C, hC, -, hzero, hbd, hpos, hleft, -, hJ, hF, hG⟩ :=
    localArcHalfCollar_holds T w τ₀ ζ₀ hτ hζ
  refine ⟨ε, hε, V, hV, hV0, C, hC, hzero, hbd, collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2),
    collarInv (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) c₁ c₂, hF, hJ, hG,
    fun p hp => hleft p ⟨hp.1, hp.2.1.le, hp.2.2⟩, fun p hp => (hpos p hp).2⟩

end Poincare4D.ThreeStageSmoothAtlasAudit

#print axioms Poincare4D.ThreeStageSmoothAtlas.localArcHalfCollar_holds
#print axioms Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_half_collar
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_half_collar
  let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw consumer {n}"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  match ci with
  | .thmInfo v =>
    unless v.value.getUsedConstants.contains `Poincare4D.ThreeStageSmoothAtlas.localArcHalfCollar_holds do
      throwError "Consumer does not consume localArcHalfCollar_holds"
  | _ => throwError "Consumer is not a theorem"
  liftIO <| IO.println "HALF_COLLAR_EXACT_RAW_CONSUMER_PASS"
