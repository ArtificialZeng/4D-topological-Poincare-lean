import LocalArcCrossingAtlas
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.ThreeStageSmoothAtlas.localArcCollarInjTarget, `LocalArcCrossingAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.localArcSeamSet, `LocalArcCrossingAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.localArcAtlasTarget, `LocalArcCrossingAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.localArcCrossingTarget, `LocalArcCrossingTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.crossChart, `LocalArcCrossing),
    (`Poincare4D.ThreeStageSmoothAtlas.halfCollarData_exists, `LocalArcCrossing),
    (`Poincare4D.ThreeStageSmoothAtlas.localArcHalfCollar_holds, `HalfCollar),
    (`Poincare4D.ThreeStageSmoothAtlas.collarReal, `HalfCollarTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.osFamily, `OutsideSeamAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.outsideSeamSet, `OutsideSeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.LocalFamily, `LocalAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.seamChart, `SeamChart),
    (`Poincare4D.ThreeStageSmoothAtlas.seamAtlasTarget, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.gMap_markFwd, `MarkedAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.diskChart_in, `KinkCharts),
    (`Poincare4D.ThreeStageSmoothAtlas.cell_ne_lower, `KinkCharts),
    (`Poincare4D.TorusNeighborhood.innerOpenPoint, `TorusNeighborhoodTarget),
    (`Poincare4D.TorusNeighborhood.correctedMark_mem_boundary, `InnerChart),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.disjoint_regions,
      `Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions),
    (`Poincare4D.FiniteKinkPlumbing.isClosedEmbedding_localsInclusion, `Poincare4D.FiniteKinkQuotient),
    (`Poincare4D.FiniteCorrectedOuterMark.correctedMark, `Poincare4D.FiniteCorrectedOuterMark),
    (`Poincare4D.CoreFramedTubeBridge.explicitAttachMap,
      `Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`LocalArcCrossingAtlasTarget, `LocalArcCrossingInj, `LocalArcCrossingAtlas]
  let required : Array Name := #[`Poincare4D.ThreeStageSmoothAtlas.localArcCollarInj_holds,
    `Poincare4D.ThreeStageSmoothAtlas.par_cross, `Poincare4D.ThreeStageSmoothAtlas.childcp3_cross,
    `Poincare4D.ThreeStageSmoothAtlas.childcp3_cross_ne, `Poincare4D.ThreeStageSmoothAtlas.seam_cross_empty,
    `Poincare4D.ThreeStageSmoothAtlas.cross_cross_same, `Poincare4D.ThreeStageSmoothAtlas.cross_cross_ne,
    `Poincare4D.ThreeStageSmoothAtlas.lasFamily, `Poincare4D.ThreeStageSmoothAtlas.lasMarkedChart,
    `Poincare4D.ThreeStageSmoothAtlas.localArcSeamSet_sub, `Poincare4D.ThreeStageSmoothAtlas.localArcAtlas_holds]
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
  for (p, t) in #[(`Poincare4D.ThreeStageSmoothAtlas.localArcCollarInj_holds,
      `Poincare4D.ThreeStageSmoothAtlas.localArcCollarInjTarget),
      (`Poincare4D.ThreeStageSmoothAtlas.localArcAtlas_holds, `Poincare4D.ThreeStageSmoothAtlas.localArcAtlasTarget)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "{p} does not have the frozen target type {t}"
  let usedBy (n : Name) : CommandElabM (Array Name) := do
    match env.find? n with
    | some (.thmInfo v) => pure v.value.getUsedConstants
    | some (.defnInfo v) => pure v.value.getUsedConstants
    | _ => throwError "Missing proof body {n}"
  for (p, c) in #[
      (`Poincare4D.ThreeStageSmoothAtlas.lcData_centre, `Poincare4D.ThreeStageSmoothAtlas.halfCollarData_exists),
      (`Poincare4D.ThreeStageSmoothAtlas.lasMap, `Poincare4D.ThreeStageSmoothAtlas.crossChart),
      (`Poincare4D.ThreeStageSmoothAtlas.cross_cross_same, `Poincare4D.ThreeStageSmoothAtlas.localArcCollarInj_holds),
      (`Poincare4D.ThreeStageSmoothAtlas.cross_cross_ne, `Poincare4D.ThreeStageSmoothAtlas.sigma_eq_of_local),
      (`Poincare4D.ThreeStageSmoothAtlas.par_cross, `Poincare4D.ThreeStageSmoothAtlas.blockMap_eq_local),
      (`Poincare4D.ThreeStageSmoothAtlas.blockMap_eq_local, `Poincare4D.ThreeStageSmoothAtlas.diskChart_in),
      (`Poincare4D.ThreeStageSmoothAtlas.childcp3_cross, `Poincare4D.TorusNeighborhood.correctedMark_mem_boundary),
      (`Poincare4D.ThreeStageSmoothAtlas.seam_cross_empty, `Poincare4D.ThreeStageSmoothAtlas.childCoord_im_neg),
      (`Poincare4D.ThreeStageSmoothAtlas.seam_cross_empty, `Poincare4D.ThreeStageSmoothAtlas.outside_ne_local),
      (`Poincare4D.ThreeStageSmoothAtlas.las_trans_oo, `Poincare4D.ThreeStageSmoothAtlas.osFamily),
      (`Poincare4D.ThreeStageSmoothAtlas.las_trans_oc, `Poincare4D.ThreeStageSmoothAtlas.contDiffOn_crossParentInvD),
      (`Poincare4D.ThreeStageSmoothAtlas.localArcAtlas_holds, `Poincare4D.ThreeStageSmoothAtlas.lasFamily),
      (`Poincare4D.ThreeStageSmoothAtlas.localArcAtlas_holds, `Poincare4D.ThreeStageSmoothAtlas.gMap_markFwd),
      (`Poincare4D.ThreeStageSmoothAtlas.localArcAtlas_holds, `Poincare4D.ThreeStageSmoothAtlas.lIsManifold)] do
    unless (← usedBy p).contains c do throwError "{p} does not consume {c}"
  for (p, c) in #[(`Poincare4D.ThreeStageSmoothAtlas.localArcAtlas_holds, `Poincare4D.ThreeStageSmoothAtlas.chartedSpaceOf),
      (`Poincare4D.ThreeStageSmoothAtlas.localArcAtlas_holds, `Poincare4D.ThreeStageSmoothAtlas.isManifoldOf)] do
    if (← usedBy p).contains c then throwError "{p} unexpectedly consumes the global-transition {c}"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "LOCAL_ARC_COLLAR_INJECTIVITY_AND_INTEGRATED_ATLAS_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "JUNCTIONS_SEAM_ATLAS_NULLITY_MAIN_TARGET_OPEN_NOT_CLAIMED"
  liftIO <| IO.println "LOCAL_ARC_ATLAS_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ThreeStageSmoothAtlasAudit

open scoped Manifold ContDiff
open Poincare4D.ThreeStageSmoothAtlas
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open Poincare4D.ThreeStageMeridian (ThreeStageLowSpineComplement)

/-- **Exact raw consumer.** It quantifies only `T`, `hT` and `v`. There is ONE `C^∞` atlas, with every point interior,
on an open set of the ORIGINAL complement. That set contains every corrected seam point
`blockIn T 2 w (correctedMark a)` of a child `w` of `v` with `‖n‖ < normalRadius` over the open local arc
(raw set-builder). In this atlas:
- the marked chart is literally `innerOpenPoint`;
- every local-arc centre carries a crossing chart whose depth-zero values are the corrected marks. -/
theorem exact_raw_local_arc_atlas (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
    (hT : Poincare4D.CoreCassonTarget.NoTerminalVertices T) (v : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 1) :
    ∃ W : Set (ThreeStageLowSpineComplement T), IsOpen W ∧
      {x : ThreeStageLowSpineComplement T | ∃ w : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 2,
        (T.children 1 w).1 = v ∧ ∃ a : Poincare4D.FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
          ‖(a.2 : ℂ)‖ < Poincare4D.GlobalSelfPlumbing.normalRadius ∧
          (∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧ a.1 = (Poincare4D.FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
            (τ : DifferentialGeometry.Topology.loopCircle)) ∧
          x.val = blockIn T 2 w (Poincare4D.FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a)} ⊆ W ∧
      ∃ A : ChartedSpace (EuclideanHalfSpace 4) W,
        @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ W _ A ∧
        (∀ x : W, @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _ A x) ∧
        (∀ j : Fin (T.kinkCount 1 v),
          ∃ c : @PartialDiffeomorph ℝ _ Poincare4D.GlobalSelfPlumbing.Ambient _ _ (EuclideanSpace ℝ (Fin 4)) _ _
              Poincare4D.GlobalSelfPlumbing.Ambient _ (EuclideanHalfSpace 4) _
              𝓘(ℝ, Poincare4D.GlobalSelfPlumbing.Ambient) (𝓡∂ 4) Poincare4D.GlobalSelfPlumbing.Ambient _ _ W _ A ∞,
            annulus (Poincare4D.TorusNeighborhood.collarWidth / 2) ⊆ c.source ∧
            ∀ (p : Poincare4D.GlobalSelfPlumbing.Ambient) (hp : p ∈ annulus (Poincare4D.TorusNeighborhood.collarWidth / 2)),
              (((c.toPartialEquiv p : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
                Poincare4D.TorusNeighborhood.innerOpenPoint T v j (annulusMark p hp)) ∧
        ∀ w : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 2, (T.children 1 w).1 = v → ∀ (τ₀ : ℝ) (ζ₀ : ℂ),
          0 < τ₀ ∧ τ₀ < 1 / 2 →
          ‖ζ₀‖ < ExplicitFiniteGeneratorTubes.radius (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 →
          ∃ ε : ℝ, 0 < ε ∧ ∃ V : Set (ℝ × ℂ), IsOpen V ∧ (τ₀, ζ₀) ∈ V ∧
            ∃ c : @PartialDiffeomorph ℝ _ Poincare4D.GlobalSelfPlumbing.Ambient _ _ (EuclideanSpace ℝ (Fin 4)) _ _
                Poincare4D.GlobalSelfPlumbing.Ambient _ (EuclideanHalfSpace 4) _
                𝓘(ℝ, Poincare4D.GlobalSelfPlumbing.Ambient) (𝓡∂ 4) Poincare4D.GlobalSelfPlumbing.Ambient _ _ W _ A ∞,
              c.source = {q : ℂ × ℂ | (q.1.re, q.2) ∈ V ∧ |q.1.im| < ε} ∧
              ∀ (q : Poincare4D.GlobalSelfPlumbing.Ambient), q ∈ c.source → q.1.im = 0 →
                ∃ a : Poincare4D.FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
                  a.1 = (Poincare4D.FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
                    ((q.1.re : ℝ) : DifferentialGeometry.Topology.loopCircle) ∧
                  (((c.toPartialEquiv q : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
                    blockIn T 2 w (Poincare4D.FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a) := by
  obtain ⟨W, hW, -, hloc, A, hM, hI, hmark, -, -, -, hcross⟩ := localArcAtlas_holds T hT v
  refine ⟨W, hW, fun x hx => hloc ?_, A, hM, hI, hmark, fun w hw τ₀ ζ₀ hτ hζ => ?_⟩
  · obtain ⟨w, hw, a, ha, ⟨τ, h0, h1, ha1⟩, hx⟩ := hx
    exact ⟨w, hw, a, ha, ⟨τ, ⟨h0, h1⟩, ha1⟩, hx⟩
  · obtain ⟨ε, hε, V, hV, hV0, -, c, hsrc, hseam, -⟩ := hcross w hw τ₀ ζ₀ hτ hζ
    refine ⟨ε, hε, V, hV, hV0, c, hsrc, fun q hq h0 => ?_⟩
    rw [hsrc] at hq
    obtain ⟨a, ha1, -, hval, -⟩ := hseam q hq h0
    exact ⟨a, ha1, hval⟩

end Poincare4D.ThreeStageSmoothAtlasAudit

#print axioms Poincare4D.ThreeStageSmoothAtlas.localArcCollarInj_holds
#print axioms Poincare4D.ThreeStageSmoothAtlas.localArcAtlas_holds
#print axioms Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_local_arc_atlas
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_local_arc_atlas
  let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw consumer {n}"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  match ci with
  | .thmInfo v =>
    unless v.value.getUsedConstants.contains `Poincare4D.ThreeStageSmoothAtlas.localArcAtlas_holds do
      throwError "Consumer does not consume localArcAtlas_holds"
  | _ => throwError "Consumer is not a theorem"
  liftIO <| IO.println "LOCAL_ARC_ATLAS_EXACT_RAW_CONSUMER_PASS"
