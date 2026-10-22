import SeamAtlas
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.ThreeStageSmoothAtlas.seamAtlasTarget, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.parentCoord, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.childCoord, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.seamJunctionTarget, `JunctionTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.compatOn, `JunctionTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.jParent, `JunctionTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.jPolar, `JunctionTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.jSrc, `JunctionTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.lasFamily, `LocalArcCrossingAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.lasSet, `LocalArcCrossingAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.LIndex, `LocalArcCrossingAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.localArcSeamSet_sub, `LocalArcCrossingAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.localArcSeamSet, `LocalArcCrossingAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.crossChart, `LocalArcCrossing),
    (`Poincare4D.ThreeStageSmoothAtlas.isOpenEmbedding_crossChart, `LocalArcCrossing),
    (`Poincare4D.ThreeStageSmoothAtlas.seamChart, `SeamChart),
    (`Poincare4D.ThreeStageSmoothAtlas.seamChart_cover, `SeamChart),
    (`Poincare4D.ThreeStageSmoothAtlas.injective_seamChart, `SeamChart),
    (`Poincare4D.ThreeStageSmoothAtlas.parentQ, `OutsideSeamAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.osFamily, `OutsideSeamAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.outsideSeamSet, `OutsideSeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.isOpen_seam_blockUnion, `SeamQuotient),
    (`Poincare4D.ThreeStageSmoothAtlas.ift_package, `SeamCoords),
    (`Poincare4D.ThreeStageSmoothAtlas.blockFamily, `BlockAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.LocalFamily, `LocalAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.lIsManifold, `LocalAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.gMap_markFwd, `MarkedAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.blockInterior, `SmoothAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.diskChart, `SmoothAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.annulusMark, `SmoothAtlasTarget),
    (`Poincare4D.ThreeStageMeridian.threeStagePrefix, `ThreeStageMeridianTarget),
    (`Poincare4D.TorusNeighborhood.innerOpenPoint, `TorusNeighborhoodTarget),
    (`Poincare4D.TorusNeighborhood.correctedMark_mem_boundary, `InnerChart),
    (`Poincare4D.FiniteNormalGerms.outsideChart, `Poincare4D.FiniteNormalCharts),
    (`Poincare4D.FiniteCorrectedOuterMark.correctedMark, `Poincare4D.FiniteCorrectedOuterMark),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockRelation),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockUnion,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient),
    (`Poincare4D.CoreFramedTubeBridge.explicitAttachMap,
      `Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`JunctionTarget, `JunctionFormula, `JunctionDeriv, `JunctionBlend, `JunctionOpen,
    `JunctionDisk, `JunctionChart, `JunctionChartOpen, `JunctionCompat, `SeamAtlas]
  let required : Array Name := #[`Poincare4D.ThreeStageSmoothAtlas.jChart,
    `Poincare4D.ThreeStageSmoothAtlas.isOpenEmbedding_jChart, `Poincare4D.ThreeStageSmoothAtlas.injective_jChart,
    `Poincare4D.ThreeStageSmoothAtlas.jChart_eq_seamChart, `Poincare4D.ThreeStageSmoothAtlas.jChart_eq_crossChart,
    `Poincare4D.ThreeStageSmoothAtlas.jChart_seam_value, `Poincare4D.ThreeStageSmoothAtlas.jChart_cover,
    `Poincare4D.ThreeStageSmoothAtlas.jParent_inverse, `Poincare4D.ThreeStageSmoothAtlas.jChild_inverse,
    `Poincare4D.ThreeStageSmoothAtlas.compatOn_of_local, `Poincare4D.ThreeStageSmoothAtlas.compat_las,
    `Poincare4D.ThreeStageSmoothAtlas.compat_jj, `Poincare4D.ThreeStageSmoothAtlas.saFamily,
    `Poincare4D.ThreeStageSmoothAtlas.seam_mem_saSet, `Poincare4D.ThreeStageSmoothAtlas.seamJunction_holds,
    `Poincare4D.ThreeStageSmoothAtlas.seamAtlas_holds]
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
  for (p, t) in #[(`Poincare4D.ThreeStageSmoothAtlas.seamJunction_holds,
      `Poincare4D.ThreeStageSmoothAtlas.seamJunctionTarget),
      (`Poincare4D.ThreeStageSmoothAtlas.seamAtlas_holds, `Poincare4D.ThreeStageSmoothAtlas.seamAtlasTarget)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "{p} does not have the frozen target type {t}"
  let usedBy (n : Name) : CommandElabM (Array Name) := do
    match env.find? n with
    | some (.thmInfo v) => pure v.value.getUsedConstants
    | some (.defnInfo v) => pure v.value.getUsedConstants
    | _ => throwError "Missing proof body {n}"
  for (p, c) in #[
      (`Poincare4D.ThreeStageSmoothAtlas.jChart, `Poincare4D.ThreeStageSmoothAtlas.cdisk),
      (`Poincare4D.ThreeStageSmoothAtlas.jChart, `Poincare4D.ThreeStageSmoothAtlas.jChildOut),
      (`Poincare4D.ThreeStageSmoothAtlas.jSeam_agree, `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam),
      (`Poincare4D.ThreeStageSmoothAtlas.jNhd_slice, `Poincare4D.ThreeStageSmoothAtlas.isOpen_seam_blockUnion),
      (`Poincare4D.ThreeStageSmoothAtlas.jNhd_slice, `Poincare4D.ThreeStageSmoothAtlas.halfball),
      (`Poincare4D.ThreeStageSmoothAtlas.jChart_eq_seamChart, `Poincare4D.ThreeStageSmoothAtlas.seamChart_parent),
      (`Poincare4D.ThreeStageSmoothAtlas.jChart_eq_crossChart, `Poincare4D.ThreeStageSmoothAtlas.crossChart_parent),
      (`Poincare4D.ThreeStageSmoothAtlas.compat_par, `Poincare4D.ThreeStageSmoothAtlas.blockFamily),
      (`Poincare4D.ThreeStageSmoothAtlas.compat_js, `Poincare4D.ThreeStageSmoothAtlas.jChart_eq_seamChart),
      (`Poincare4D.ThreeStageSmoothAtlas.compat_js, `Poincare4D.ThreeStageSmoothAtlas.injective_seamChart),
      (`Poincare4D.ThreeStageSmoothAtlas.compat_js, `Poincare4D.ThreeStageSmoothAtlas.parentQ),
      (`Poincare4D.ThreeStageSmoothAtlas.compat_sj, `Poincare4D.ThreeStageSmoothAtlas.jChart_eq_seamChart),
      (`Poincare4D.ThreeStageSmoothAtlas.compat_jx, `Poincare4D.ThreeStageSmoothAtlas.jChart_eq_crossChart),
      (`Poincare4D.ThreeStageSmoothAtlas.compat_jx, `Poincare4D.ThreeStageSmoothAtlas.contDiffOn_crossParentInvD),
      (`Poincare4D.ThreeStageSmoothAtlas.compat_xj, `Poincare4D.ThreeStageSmoothAtlas.jChart_eq_crossChart),
      (`Poincare4D.ThreeStageSmoothAtlas.cross_j_ne, `Poincare4D.ThreeStageSmoothAtlas.sigma_eq_of_local),
      (`Poincare4D.ThreeStageSmoothAtlas.seam_j_ne, `Poincare4D.ThreeStageSmoothAtlas.jBase_sep),
      (`Poincare4D.ThreeStageSmoothAtlas.compat_las, `Poincare4D.ThreeStageSmoothAtlas.compat_par),
      (`Poincare4D.ThreeStageSmoothAtlas.compat_las, `Poincare4D.ThreeStageSmoothAtlas.compat_child),
      (`Poincare4D.ThreeStageSmoothAtlas.compat_las, `Poincare4D.ThreeStageSmoothAtlas.compat_sj),
      (`Poincare4D.ThreeStageSmoothAtlas.compat_las, `Poincare4D.ThreeStageSmoothAtlas.compat_js),
      (`Poincare4D.ThreeStageSmoothAtlas.compat_las, `Poincare4D.ThreeStageSmoothAtlas.compat_xj),
      (`Poincare4D.ThreeStageSmoothAtlas.compat_las, `Poincare4D.ThreeStageSmoothAtlas.compat_jx),
      (`Poincare4D.ThreeStageSmoothAtlas.compat_jj_ne, `Poincare4D.ThreeStageSmoothAtlas.blockFamily),
      (`Poincare4D.ThreeStageSmoothAtlas.seamJunction_holds, `Poincare4D.ThreeStageSmoothAtlas.isOpenEmbedding_jChart),
      (`Poincare4D.ThreeStageSmoothAtlas.seamJunction_holds, `Poincare4D.ThreeStageSmoothAtlas.compat_las),
      (`Poincare4D.ThreeStageSmoothAtlas.seamJunction_holds, `Poincare4D.ThreeStageSmoothAtlas.jChart_cover),
      (`Poincare4D.ThreeStageSmoothAtlas.saFamily, `Poincare4D.ThreeStageSmoothAtlas.lasFamily),
      (`Poincare4D.ThreeStageSmoothAtlas.saFamily, `Poincare4D.ThreeStageSmoothAtlas.compat_las),
      (`Poincare4D.ThreeStageSmoothAtlas.saFamily, `Poincare4D.ThreeStageSmoothAtlas.compat_jj),
      (`Poincare4D.ThreeStageSmoothAtlas.seam_mem_saSet, `Poincare4D.ThreeStageSmoothAtlas.jChart_cover),
      (`Poincare4D.ThreeStageSmoothAtlas.seam_mem_saSet, `Poincare4D.ThreeStageSmoothAtlas.seamChart_cover),
      (`Poincare4D.ThreeStageSmoothAtlas.seam_mem_saSet, `Poincare4D.ThreeStageSmoothAtlas.localArcSeamSet_sub),
      (`Poincare4D.ThreeStageSmoothAtlas.seamAtlas_holds, `Poincare4D.ThreeStageSmoothAtlas.saFamily),
      (`Poincare4D.ThreeStageSmoothAtlas.seamAtlas_holds, `Poincare4D.ThreeStageSmoothAtlas.seam_mem_saSet),
      (`Poincare4D.ThreeStageSmoothAtlas.seamAtlas_holds, `Poincare4D.ThreeStageSmoothAtlas.gMap_markFwd),
      (`Poincare4D.ThreeStageSmoothAtlas.seamAtlas_holds, `Poincare4D.ThreeStageSmoothAtlas.lIsManifold)] do
    unless (← usedBy p).contains c do throwError "{p} does not consume {c}"
  for (p, c) in #[(`Poincare4D.ThreeStageSmoothAtlas.seamAtlas_holds, `Poincare4D.ThreeStageSmoothAtlas.chartedSpaceOf),
      (`Poincare4D.ThreeStageSmoothAtlas.seamAtlas_holds, `Poincare4D.ThreeStageSmoothAtlas.isManifoldOf)] do
    if (← usedBy p).contains c then throwError "{p} unexpectedly consumes the global-transition {c}"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "SEAM_JUNCTION_AND_SEAM_ATLAS_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "WORKING_INTERIOR_NULLITY_IMMERSED_CAP_DEPTH0_CORNERS_GLOBAL_ATLAS_DET_MAIN_TARGET_OPEN_NOT_CLAIMED"
  liftIO <| IO.println "SEAM_ATLAS_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ThreeStageSmoothAtlasAudit

open scoped Manifold ContDiff
open Topology
open Poincare4D.ThreeStageSmoothAtlas
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open Poincare4D.ThreeStageMeridian (ThreeStageLowSpineComplement)

/-- **Exact raw consumer of the seam atlas.** It quantifies only `T`, `hT` and `v`. There is ONE `C^∞` atlas, with
every point interior, on an open set of the ORIGINAL complement. That set contains:
- every non-boundary point of the block `v` and of each child block `w` of `v`;
- EVERY corrected seam point `blockIn T 2 w (correctedMark a)` with `‖n‖ < normalRadius`, at every circle parameter
  (no arc restriction).
In this atlas the marked chart is literally `innerOpenPoint`. -/
theorem exact_raw_seam_atlas (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
    (hT : Poincare4D.CoreCassonTarget.NoTerminalVertices T) (v : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 1) :
    ∃ W : Set (ThreeStageLowSpineComplement T), IsOpen W ∧
      (∀ p ∈ Poincare4D.ThreeStageSmoothAtlas.blockInterior (T.sign 1 v),
        ∀ h : blockIn T 1 v p ∈ Poincare4D.ThreeStageMeridian.threeStagePrefix T \ Poincare4D.ThreeStageMeridian.lowSpine T,
          (⟨blockIn T 1 v p, h⟩ : ThreeStageLowSpineComplement T) ∈ W) ∧
      (∀ w : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 2, (T.children 1 w).1 = v →
        ∀ p ∈ Poincare4D.ThreeStageSmoothAtlas.blockInterior (T.sign 2 w),
        ∀ h : blockIn T 2 w p ∈ Poincare4D.ThreeStageMeridian.threeStagePrefix T \ Poincare4D.ThreeStageMeridian.lowSpine T,
          (⟨blockIn T 2 w p, h⟩ : ThreeStageLowSpineComplement T) ∈ W) ∧
      (∀ w : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 2, (T.children 1 w).1 = v →
        ∀ a : Poincare4D.FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
        ‖(a.2 : ℂ)‖ < Poincare4D.GlobalSelfPlumbing.normalRadius →
        ∀ h : blockIn T 2 w (Poincare4D.FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a) ∈
            Poincare4D.ThreeStageMeridian.threeStagePrefix T \ Poincare4D.ThreeStageMeridian.lowSpine T,
          (⟨_, h⟩ : ThreeStageLowSpineComplement T) ∈ W) ∧
      ∃ A : ChartedSpace (EuclideanHalfSpace 4) W,
        @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ W _ A ∧
        (∀ x : W, @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _ A x) ∧
        ∀ j : Fin (T.kinkCount 1 v),
          ∃ c : @PartialDiffeomorph ℝ _ Poincare4D.GlobalSelfPlumbing.Ambient _ _ (EuclideanSpace ℝ (Fin 4)) _ _
              Poincare4D.GlobalSelfPlumbing.Ambient _ (EuclideanHalfSpace 4) _
              𝓘(ℝ, Poincare4D.GlobalSelfPlumbing.Ambient) (𝓡∂ 4) Poincare4D.GlobalSelfPlumbing.Ambient _ _ W _ A ∞,
            annulus (Poincare4D.TorusNeighborhood.collarWidth / 2) ⊆ c.source ∧
            ∀ (p : Poincare4D.GlobalSelfPlumbing.Ambient) (hp : p ∈ annulus (Poincare4D.TorusNeighborhood.collarWidth / 2)),
              (((c.toPartialEquiv p : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
                Poincare4D.TorusNeighborhood.innerOpenPoint T v j (annulusMark p hp) := by
  obtain ⟨W, hW, hpar, hchild, hseam, A, hM, hI, hmark⟩ := seamAtlas_holds T hT v
  exact ⟨W, hW, hpar, hchild, hseam, A, hM, hI, hmark⟩

/-- **Exact raw consumer of one junction.** For a child `w` of `v` and the junction `τ_j` (`1/2` or `0 ≡ 1`), an
actual open embedding into the ORIGINAL quotient, off the low spine, on an explicit box around `τ_j`. Its depth-zero
values are the UNCHANGED corrected marks at the circle parameter `Re x`. Every corrected mark over `τ_j` is a value. -/
theorem exact_raw_junction (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
    (v : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 1) (w : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 2)
    (hw : (T.children 1 w).1 = v) (j : Bool) :
    ∃ η : ℝ, 0 < η ∧ ∃ S : Set (ℂ × ℂ), S = {q : ℂ × ℂ | |q.1.re - (if j then 1 / 2 else 0)| < η ∧ |q.1.im| < η ∧
        ‖q.2‖ < ExplicitFiniteGeneratorTubes.radius (T.sign 1 (T.children 1 w).1) (T.children 1 w).2} ∧
      ∃ Ψ : S → BlockUnion T,
      IsOpenEmbedding Ψ ∧
      (∀ q : S, Ψ q ∈ Poincare4D.ThreeStageMeridian.threeStagePrefix T \ Poincare4D.ThreeStageMeridian.lowSpine T) ∧
      (∀ q : S, (q : ℂ × ℂ).1.im = 0 →
        ∃ a : Poincare4D.FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
          a.1 = (Poincare4D.FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
            (((q : ℂ × ℂ).1.re : ℝ) : DifferentialGeometry.Topology.loopCircle) ∧
          (a.2 : ℂ) = (Poincare4D.GlobalSelfPlumbing.normalRadius /
            ExplicitFiniteGeneratorTubes.radius (T.sign 1 (T.children 1 w).1) (T.children 1 w).2) • (q : ℂ × ℂ).2 ∧
          Ψ q = blockIn T 2 w (Poincare4D.FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a)) ∧
      ∀ a : Poincare4D.FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
        ‖(a.2 : ℂ)‖ < Poincare4D.GlobalSelfPlumbing.normalRadius →
        a.1 = (Poincare4D.FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
          (((if j then 1 / 2 else 0 : ℝ) : ℝ) : DifferentialGeometry.Topology.loopCircle) →
        blockIn T 2 w (Poincare4D.FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a) ∈ Set.range Ψ := by
  obtain ⟨η, hη, Ψ, hemb, hmem, -, -, hseam, hcov, -⟩ := seamJunction_holds T v ⟨w, hw⟩ j
  exact ⟨η, hη, _, rfl, Ψ, hemb, hmem, hseam, hcov⟩

end Poincare4D.ThreeStageSmoothAtlasAudit

#print axioms Poincare4D.ThreeStageSmoothAtlas.seamJunction_holds
#print axioms Poincare4D.ThreeStageSmoothAtlas.seamAtlas_holds
#print axioms Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_seam_atlas
#print axioms Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_junction
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for (n, p) in #[(`Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_seam_atlas,
      `Poincare4D.ThreeStageSmoothAtlas.seamAtlas_holds),
      (`Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_junction, `Poincare4D.ThreeStageSmoothAtlas.seamJunction_holds)] do
    let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Invalid exact raw consumer {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
    match ci with
    | .thmInfo v =>
      unless v.value.getUsedConstants.contains p do throwError "Consumer {n} does not consume {p}"
    | _ => throwError "Consumer {n} is not a theorem"
  liftIO <| IO.println "SEAM_ATLAS_EXACT_RAW_CONSUMER_PASS"
