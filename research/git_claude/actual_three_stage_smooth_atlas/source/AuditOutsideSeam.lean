import OutsideSeamAtlas
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.ThreeStageSmoothAtlas.outsideSeamSet, `OutsideSeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.outsideSeamAtlasTarget, `OutsideSeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.outsideSeamCompatibleAtlasTarget, `OutsideSeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.seamAtlasTarget, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.actualSmoothAtlasTarget, `SmoothAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.seamChart, `SeamChart),
    (`Poincare4D.ThreeStageSmoothAtlas.seamEps, `SeamChart),
    (`Poincare4D.ThreeStageSmoothAtlas.isOpenEmbedding_seamChart, `SeamChart),
    (`Poincare4D.ThreeStageSmoothAtlas.seamChart_parent_value, `SeamChart),
    (`Poincare4D.ThreeStageSmoothAtlas.seamChart_child_value, `SeamChart),
    (`Poincare4D.ThreeStageSmoothAtlas.isOpen_seam_blockUnion, `SeamQuotient),
    (`Poincare4D.ThreeStageSmoothAtlas.ift_package, `SeamCoords),
    (`Poincare4D.ThreeStageSmoothAtlas.childInv, `SeamCoords),
    (`Poincare4D.ThreeStageSmoothAtlas.gamma_mem_corridor, `SeamJacobian),
    (`Poincare4D.ThreeStageSmoothAtlas.wFamily, `MarkedAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.gMap_markFwd, `MarkedAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.depthOneSet, `MarkedAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.blockFamily, `BlockAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.diskChart_eq_outsideChart, `KinkCharts),
    (`Poincare4D.TorusNeighborhood.innerOpenPoint, `TorusNeighborhoodTarget),
    (`Poincare4D.TorusNeighborhood.innerChart_holds, `InnerChart),
    (`Poincare4D.TorusNeighborhood.child_not_mem_grandchild_region, `InnerChart),
    (`Poincare4D.TorusNeighborhood.correctedMark_mem_boundary, `InnerChart),
    (`Poincare4D.DistinguishedTorus.isEmbedding_blockIn, `TorusEmbedding),
    (`Poincare4D.ThreeStageMeridian.depth2_mem, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.lowSpine, `ThreeStageMeridianTarget),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.disjoint_regions,
      `Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient),
    (`Poincare4D.FiniteKinkBoundary.boundarySet, `Poincare4D.FiniteKinkBoundaryDefs)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OutsideSeamTarget, `LocalAtlas, `OutsideSeamAtlas]
  let required : Array Name := #[`Poincare4D.ThreeStageSmoothAtlas.LocalFamily,
    `Poincare4D.ThreeStageSmoothAtlas.lIsManifold, `Poincare4D.ThreeStageSmoothAtlas.lChartDiffeo,
    `Poincare4D.ThreeStageSmoothAtlas.isOpen_blockIn_two_image, `Poincare4D.ThreeStageSmoothAtlas.par_seam,
    `Poincare4D.ThreeStageSmoothAtlas.child_seam, `Poincare4D.ThreeStageSmoothAtlas.seam_seam_same,
    `Poincare4D.ThreeStageSmoothAtlas.parent_base_inj, `Poincare4D.ThreeStageSmoothAtlas.osFamily,
    `Poincare4D.ThreeStageSmoothAtlas.isOpen_outsideSeamSet, `Poincare4D.ThreeStageSmoothAtlas.osMarkedChart,
    `Poincare4D.ThreeStageSmoothAtlas.outsideSeamCompatibleAtlas_holds,
    `Poincare4D.ThreeStageSmoothAtlas.outsideSeamAtlas_holds]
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
  for (p, t) in #[(`Poincare4D.ThreeStageSmoothAtlas.outsideSeamAtlas_holds,
      `Poincare4D.ThreeStageSmoothAtlas.outsideSeamAtlasTarget),
      (`Poincare4D.ThreeStageSmoothAtlas.outsideSeamCompatibleAtlas_holds,
        `Poincare4D.ThreeStageSmoothAtlas.outsideSeamCompatibleAtlasTarget)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "{p} does not have the frozen target type {t}"
  let usedBy (n : Name) : CommandElabM (Array Name) := do
    match env.find? n with
    | some (.thmInfo v) => pure v.value.getUsedConstants
    | some (.defnInfo v) => pure v.value.getUsedConstants
    | _ => throwError "Missing proof body {n}"
  -- the proofs consume the actual seam chart, the A = ∅ seam openness, the IFT inverse, the slit-plane
  -- inverse, the original separation and the CP4 marking; the atlas is the LOCAL-overlap one
  for (p, c) in #[(`Poincare4D.ThreeStageSmoothAtlas.osMap, `Poincare4D.ThreeStageSmoothAtlas.seamChart),
      (`Poincare4D.ThreeStageSmoothAtlas.isOpen_blockIn_two_image,
        `Poincare4D.ThreeStageSmoothAtlas.isOpen_seam_blockUnion),
      (`Poincare4D.ThreeStageSmoothAtlas.parentQ, `Poincare4D.ThreeStageSmoothAtlas.ift_package),
      (`Poincare4D.ThreeStageSmoothAtlas.os_trans_ps, `Poincare4D.ThreeStageSmoothAtlas.parentQ),
      (`Poincare4D.ThreeStageSmoothAtlas.os_trans_cs, `Poincare4D.ThreeStageSmoothAtlas.childInv),
      (`Poincare4D.ThreeStageSmoothAtlas.os_trans_cs, `Poincare4D.ThreeStageSmoothAtlas.contDiffOn_childInv),
      (`Poincare4D.ThreeStageSmoothAtlas.par_seam, `Poincare4D.ThreeStageSmoothAtlas.seamChart_parent_value),
      (`Poincare4D.ThreeStageSmoothAtlas.child_seam, `Poincare4D.ThreeStageSmoothAtlas.seamChart_child_value),
      (`Poincare4D.ThreeStageSmoothAtlas.child_seam, `Poincare4D.TorusNeighborhood.correctedMark_mem_boundary),
      (`Poincare4D.ThreeStageSmoothAtlas.child_ne_parent,
        `Poincare4D.TorusNeighborhood.child_not_mem_grandchild_region),
      (`Poincare4D.ThreeStageSmoothAtlas.seam_seam_same, `Poincare4D.ThreeStageSmoothAtlas.parent_base_inj),
      (`Poincare4D.ThreeStageSmoothAtlas.parent_base_inj, `Poincare4D.ThreeStageSmoothAtlas.gamma_mem_corridor),
      (`Poincare4D.ThreeStageSmoothAtlas.outsideSeamCompatibleAtlas_holds,
        `Poincare4D.ThreeStageSmoothAtlas.gMap_markFwd),
      (`Poincare4D.ThreeStageSmoothAtlas.outsideSeamCompatibleAtlas_holds,
        `Poincare4D.ThreeStageSmoothAtlas.lIsManifold),
      (`Poincare4D.ThreeStageSmoothAtlas.outsideSeamCompatibleAtlas_holds,
        `Poincare4D.ThreeStageSmoothAtlas.osFamily)] do
    unless (← usedBy p).contains c do throwError "{p} does not consume {c}"
  for (p, c) in #[(`Poincare4D.ThreeStageSmoothAtlas.outsideSeamCompatibleAtlas_holds,
      `Poincare4D.ThreeStageSmoothAtlas.chartedSpaceOf),
      (`Poincare4D.ThreeStageSmoothAtlas.outsideSeamCompatibleAtlas_holds,
        `Poincare4D.ThreeStageSmoothAtlas.isManifoldOf),
      (`Poincare4D.ThreeStageSmoothAtlas.lIsManifold, `Poincare4D.ThreeStageSmoothAtlas.SmoothFamily)] do
    if (← usedBy p).contains c then throwError "{p} unexpectedly consumes the global-transition {c}"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "OUTSIDE_SEAM_ATLAS_AND_COMPATIBLE_ATLAS_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "LOCAL_ARC_JUNCTIONS_SEAM_ATLAS_DEPTH0_CORNERS_NULLITY_MAIN_TARGET_OPEN_NOT_CLAIMED"
  liftIO <| IO.println "OUTSIDE_SEAM_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ThreeStageSmoothAtlasAudit

open scoped Manifold ContDiff
open Poincare4D.ThreeStageSmoothAtlas
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open Poincare4D.ThreeStageMeridian (ThreeStageLowSpineComplement)

/-- **Exact raw consumer.** It quantifies only `T`, `hT` and `v`. The footprint `S` is written out from the
ORIGINAL sets:
- the non-boundary points of block `v`;
- the non-boundary points of every depth-2 child;
- the range of every concrete seam chart.

It is open in the ORIGINAL complement and carries ONE `C^∞` atlas with every point interior, in which:
- the marked chart has value literally `innerOpenPoint T v j (annulusMark p)`;
- every seam chart, on its raw box `{1/2 < Re x < 1, |Im x| < 1/16, ‖ζ‖ < δ}`, is a partial diffeomorphism with
  value `seamChart T w`. -/
theorem exact_raw_outside_seam_atlas (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
    (hT : Poincare4D.CoreCassonTarget.NoTerminalVertices T)
    (v : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 1) :
    let S : Set (ThreeStageLowSpineComplement T) :=
      {x | x.val ∈ blockIn T 1 v '' {p | p ∉ Poincare4D.FiniteKinkBoundary.boundarySet (T.sign 1 v)}} ∪
        {x | ∃ w : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 2, (T.children 1 w).1 = v ∧
          (x.val ∈ blockIn T 2 w '' {p | p ∉ Poincare4D.FiniteKinkBoundary.boundarySet (T.sign 2 w)} ∨
           x.val ∈ Set.range (seamChart T w))}
    IsOpen S ∧
    ∃ A : ChartedSpace (EuclideanHalfSpace 4) S,
      @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ S _ A ∧
      (∀ x : S, @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _ A x) ∧
      (∀ j : Fin (T.kinkCount 1 v),
        ∃ c : @PartialDiffeomorph ℝ _ Poincare4D.GlobalSelfPlumbing.Ambient _ _ (EuclideanSpace ℝ (Fin 4)) _ _
            Poincare4D.GlobalSelfPlumbing.Ambient _ (EuclideanHalfSpace 4) _
            𝓘(ℝ, Poincare4D.GlobalSelfPlumbing.Ambient) (𝓡∂ 4) Poincare4D.GlobalSelfPlumbing.Ambient _ _ S _ A ∞,
          {p : Poincare4D.GlobalSelfPlumbing.Ambient | |‖p.1‖ - 1| < 1 / 64 ∧ |‖p.2‖ - 1| < 1 / 64} ⊆ c.source ∧
          ∀ (p : Poincare4D.GlobalSelfPlumbing.Ambient) (hp : p ∈ annulus (Poincare4D.TorusNeighborhood.collarWidth / 2)),
            (((c.toPartialEquiv p : S) : ThreeStageLowSpineComplement T) : BlockUnion T) =
              Poincare4D.TorusNeighborhood.innerOpenPoint T v j (annulusMark p hp)) ∧
      ∀ w : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 2, (T.children 1 w).1 = v →
        ∃ c : @PartialDiffeomorph ℝ _ Poincare4D.GlobalSelfPlumbing.Ambient _ _ (EuclideanSpace ℝ (Fin 4)) _ _
            Poincare4D.GlobalSelfPlumbing.Ambient _ (EuclideanHalfSpace 4) _
            𝓘(ℝ, Poincare4D.GlobalSelfPlumbing.Ambient) (𝓡∂ 4) Poincare4D.GlobalSelfPlumbing.Ambient _ _ S _ A ∞,
          c.source = {q : Poincare4D.GlobalSelfPlumbing.Ambient | 1 / 2 < q.1.re ∧ q.1.re < 1 ∧ |q.1.im| < 1 / 16 ∧
            ‖q.2‖ < ExplicitFiniteGeneratorTubes.radius (T.sign 1 (T.children 1 w).1) (T.children 1 w).2} ∧
          ∀ (q : Poincare4D.GlobalSelfPlumbing.Ambient) (hq : q ∈ seamSrc (seamDelta T w) seamEps),
            (((c.toPartialEquiv q : S) : ThreeStageLowSpineComplement T) : BlockUnion T) = seamChart T w ⟨q, hq⟩ := by
  intro S
  obtain ⟨ho, A, hM, hI, hmark, hseam, -, -⟩ := outsideSeamCompatibleAtlas_holds T hT v
  refine ⟨ho, A, hM, hI, fun j => ?_, fun w hw => ?_⟩
  · obtain ⟨c, hc, hv⟩ := hmark j
    refine ⟨c, fun p hp => hc ?_, hv⟩
    have h64 : Poincare4D.TorusNeighborhood.collarWidth / 2 = 1 / 64 := by
      rw [Poincare4D.TorusNeighborhood.collarWidth]; norm_num
    change |‖p.1‖ - 1| < Poincare4D.TorusNeighborhood.collarWidth / 2 ∧
      |‖p.2‖ - 1| < Poincare4D.TorusNeighborhood.collarWidth / 2
    rw [h64]
    exact hp
  · obtain ⟨c, hc, hv⟩ := hseam w hw
    exact ⟨c, hc, hv⟩

end Poincare4D.ThreeStageSmoothAtlasAudit

#print axioms Poincare4D.ThreeStageSmoothAtlas.outsideSeamAtlas_holds
#print axioms Poincare4D.ThreeStageSmoothAtlas.outsideSeamCompatibleAtlas_holds
#print axioms Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_outside_seam_atlas
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_outside_seam_atlas
  let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw consumer {n}"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  match ci with
  | .thmInfo v =>
    unless v.value.getUsedConstants.contains `Poincare4D.ThreeStageSmoothAtlas.outsideSeamCompatibleAtlas_holds do
      throwError "Consumer does not consume outsideSeamCompatibleAtlas_holds"
  | _ => throwError "Consumer is not a theorem"
  liftIO <| IO.println "OUTSIDE_SEAM_ATLAS_EXACT_RAW_CONSUMER_PASS"
