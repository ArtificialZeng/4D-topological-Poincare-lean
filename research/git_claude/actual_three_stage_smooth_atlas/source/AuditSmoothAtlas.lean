import MarkedAtlas
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.ThreeStageSmoothAtlas.kinkPlumbingTarget, `SmoothAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.blockAtlasTarget, `SmoothAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.depthOneMarkedAtlasTarget, `SmoothAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.actualSmoothAtlasTarget, `SmoothAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.diskChart, `SmoothAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.plumbSwap, `SmoothAtlasTarget),
    (`Poincare4D.FiniteKinkPlumbing.port_coherence, `Poincare4D.FiniteKinkQuotient),
    (`Poincare4D.FiniteKinkPlumbing.Space, `Poincare4D.FiniteKinkQuotient),
    (`Poincare4D.KinkyPlumbing.closedPlumbingHomeomorph, `Poincare4D.KinkyPlumbing),
    (`Poincare4D.KinkyPlumbing.signedSwap, `Poincare4D.KinkyPlumbing),
    (`Poincare4D.GlobalSelfPlumbing.localPorts, `Poincare4D.GlobalSelfPlumbing),
    (`Poincare4D.FiniteKinkPorts.outsidePort, `Poincare4D.FiniteKinkPorts),
    (`Poincare4D.FiniteNormalGerms.outsideChart, `Poincare4D.FiniteNormalCharts),
    (`Poincare4D.FiniteNormalGerms.localChart, `Poincare4D.FiniteNormalCharts),
    (`Poincare4D.FiniteKinkBoundary.boundarySet, `Poincare4D.FiniteKinkBoundaryDefs),
    (`Poincare4D.TorusNeighborhood.innerOpenPoint, `TorusNeighborhoodTarget),
    (`Poincare4D.ThreeStageMeridian.ThreeStageLowSpineComplement, `ThreeStageMeridianTarget),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockUnion,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient),
    (`Poincare4D.InteriorHalfSpace.modelChart, `Poincare4D.PlumbingInteriorHalfSpace),
    (`Poincare4D.GlobalPlumbingInteriorAtlas.ambientEquiv, `Poincare4D.GlobalPlumbingInteriorAtlas),
    (`Poincare4D.FiniteKinkBoundary.localInclusion_mem_iff, `Poincare4D.FiniteKinkBoundaryDefs),
    (`Poincare4D.TorusNeighborhood.isOpen_blockIn_image, `InnerChart),
    (`Poincare4D.TorusNeighborhood.innerChart_holds, `InnerChart),
    (`Poincare4D.DistinguishedTorus.isEmbedding_blockIn, `TorusEmbedding),
    (`Poincare4D.ThreeStageMeridian.lowSpine, `ThreeStageMeridianTarget),
    (`DifferentialGeometry.Topology.adjunction_cell_eq_lower_iff,
      `DifferentialGeometry.Topology.Attachment.Basic)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SmoothAtlasTarget, `KinkCharts, `BlockAtlas, `MarkedAtlas]
  let required : Array Name := #[`Poincare4D.ThreeStageSmoothAtlas.diskChart_le,
    `Poincare4D.ThreeStageSmoothAtlas.cell_ne_lower, `Poincare4D.ThreeStageSmoothAtlas.isOpenMap_diskChart,
    `Poincare4D.ThreeStageSmoothAtlas.isOpenEmbedding_diskChart, `Poincare4D.ThreeStageSmoothAtlas.plumbing_overlap,
    `Poincare4D.ThreeStageSmoothAtlas.diskChart_disjoint, `Poincare4D.ThreeStageSmoothAtlas.kinkPlumbing_holds,
    `Poincare4D.ThreeStageSmoothAtlas.transition_eq, `Poincare4D.ThreeStageSmoothAtlas.isManifoldOf,
    `Poincare4D.ThreeStageSmoothAtlas.chartDiffeo, `Poincare4D.ThreeStageSmoothAtlas.blockFamily,
    `Poincare4D.ThreeStageSmoothAtlas.blockAtlas_holds, `Poincare4D.ThreeStageSmoothAtlas.isClosed_lowSpine,
    `Poincare4D.ThreeStageSmoothAtlas.wFamily, `Poincare4D.ThreeStageSmoothAtlas.gMap_markFwd,
    `Poincare4D.ThreeStageSmoothAtlas.markedChart, `Poincare4D.ThreeStageSmoothAtlas.depthOneMarkedAtlas_holds]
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
  for (p, t) in #[(`Poincare4D.ThreeStageSmoothAtlas.kinkPlumbing_holds,
      `Poincare4D.ThreeStageSmoothAtlas.kinkPlumbingTarget),
      (`Poincare4D.ThreeStageSmoothAtlas.blockAtlas_holds, `Poincare4D.ThreeStageSmoothAtlas.blockAtlasTarget),
      (`Poincare4D.ThreeStageSmoothAtlas.depthOneMarkedAtlas_holds,
        `Poincare4D.ThreeStageSmoothAtlas.depthOneMarkedAtlasTarget)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "{p} does not have the frozen target type {t}"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "CP2_KINK_PLUMBING_CP3_BLOCK_ATLAS_CP4_DEPTH_ONE_MARKED_ATLAS_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "MAIN_ACTUAL_SMOOTH_ATLAS_TARGET_OPEN_NOT_CLAIMED"
  liftIO <| IO.println "SMOOTH_ATLAS_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ThreeStageSmoothAtlasAudit

open Poincare4D.ThreeStageSmoothAtlas

/-- Exact raw consumer of CP2. For the actual block of any signs, every kink `k` and every raw point `(b, w)`
with `dist b (center (k,false)) < normalRadius` and `‖w‖ < normalRadius`, the left-port disk chart at
`(b, w)` and the right-port disk chart at the raw plumbing swap `(center (k,true) + twist w,
twist (b − center (k,false)))` give the SAME point of the actual block. Both charts are open embeddings. -/
theorem exact_raw_plumbing_transition (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (b w : ℂ)
    (hb : dist b (Poincare4D.FiniteKinkPorts.center (k, false)) < Poincare4D.GlobalSelfPlumbing.normalRadius)
    (hw : ‖w‖ < Poincare4D.GlobalSelfPlumbing.normalRadius) :
    ∃ (hp : ((b, w) : ℂ × ℂ) ∈ diskSource (k, false))
      (hq : ((Poincare4D.FiniteKinkPorts.center (k, true) + Poincare4D.KinkyPlumbing.planeTwist (sign k) w,
        Poincare4D.KinkyPlumbing.planeTwist (sign k) (b - Poincare4D.FiniteKinkPorts.center (k, false))) : ℂ × ℂ) ∈
          diskSource (k, true)),
      diskChart sign (k, false) ⟨(b, w), hp⟩ = diskChart sign (k, true) ⟨_, hq⟩ ∧
      Topology.IsOpenEmbedding (diskChart sign (k, false)) ∧ Topology.IsOpenEmbedding (diskChart sign (k, true)) := by
  obtain ⟨hemb, -, -, -, hover, hmem, -, -⟩ := kinkPlumbing_holds n sign
  have hnr : Poincare4D.GlobalSelfPlumbing.normalRadius < 1 / 2 := by norm_num
  have hp : ((b, w) : ℂ × ℂ) ∈ diskSource (k, false) := ⟨hb.trans hnr, hw⟩
  refine ⟨hp, hmem k (b, w) hp hb, ?_, hemb _, hemb _⟩
  exact (hover k ⟨(b, w), hp⟩ ⟨_, hmem k (b, w) hp hb⟩).mpr ⟨hb, rfl⟩

/-- Exact raw consumer of CP3. For the actual block of any signs, the raw subtype of points off the
original physical boundary carries a half-space charted space that is a `C^∞` manifold. Every point is
interior. -/
theorem exact_raw_block_atlas (n : ℕ) (sign : Fin n → Bool) :
    ∃ A : ChartedSpace (EuclideanHalfSpace 4)
        {x : Poincare4D.FiniteKinkPlumbing.Space sign // x ∉ Poincare4D.FiniteKinkBoundary.boundarySet sign},
      @IsManifold ℝ _ _ _ _ _ _ (modelWithCornersEuclideanHalfSpace 4) ((⊤ : ℕ∞) : WithTop ℕ∞)
          {x : Poincare4D.FiniteKinkPlumbing.Space sign // x ∉ Poincare4D.FiniteKinkBoundary.boundarySet sign} _ A ∧
        ∀ x, @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (modelWithCornersEuclideanHalfSpace 4) _ _ A x := by
  obtain ⟨A, hA, hI, -, -⟩ := blockAtlas_holds n sign
  exact ⟨A, hA, hI⟩

/-- Exact raw consumer of CP4, in the input format of the native immersed cap (except the cut-loop
nullity, which is a separate obligation). For the ORIGINAL `T`, `v` and kink `j`:
- an open set of the original complement containing every non-boundary point of block `v` off the spine;
- a `T2`, `C^∞` half-space manifold structure on it, with every point interior;
- a `PartialDiffeomorph` from `ℂ × ℂ` whose source contains the raw annulus `|‖p_i‖ − 1| < 1/64`, with
  values `innerOpenPoint T v j` at the raw marking. -/
theorem exact_raw_marked_chart (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
    (hT : Poincare4D.CoreCassonTarget.NoTerminalVertices T) (v : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 1)
    (j : Fin (T.kinkCount 1 v)) :
    ∃ W : Set (Poincare4D.ThreeStageMeridian.ThreeStageLowSpineComplement T), IsOpen W ∧ T2Space W ∧
      ∃ A : ChartedSpace (EuclideanHalfSpace 4) W,
        @IsManifold ℝ _ _ _ _ _ _ (modelWithCornersEuclideanHalfSpace 4) ((⊤ : ℕ∞) : WithTop ℕ∞) W _ A ∧
        (∀ x : W, @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (modelWithCornersEuclideanHalfSpace 4) _ _ A x) ∧
        ∃ c : @PartialDiffeomorph ℝ _ (ℂ × ℂ) _ _ (EuclideanSpace ℝ (Fin 4)) _ _ (ℂ × ℂ) _ (EuclideanHalfSpace 4) _
            (modelWithCornersSelf ℝ (ℂ × ℂ)) (modelWithCornersEuclideanHalfSpace 4) (ℂ × ℂ) _ _ W _ A
            ((⊤ : ℕ∞) : WithTop ℕ∞),
          (∀ p : ℂ × ℂ, |‖p.1‖ - 1| < 1 / 64 → |‖p.2‖ - 1| < 1 / 64 → p ∈ c.toPartialEquiv.source) ∧
          ∀ (p : ℂ × ℂ) (hp : p ∈ annulus (Poincare4D.TorusNeighborhood.collarWidth / 2)),
            (((c.toPartialEquiv p : W) : Poincare4D.ThreeStageMeridian.ThreeStageLowSpineComplement T) :
              Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockUnion T) =
              Poincare4D.TorusNeighborhood.innerOpenPoint T v j (annulusMark p hp) := by
  obtain ⟨W, hW, -, A, hA, hI, hc⟩ := depthOneMarkedAtlas_holds T hT v
  obtain ⟨c, hsrc, hval⟩ := hc j
  have hcw : Poincare4D.TorusNeighborhood.collarWidth / 2 = 1 / 64 := by
    norm_num [Poincare4D.TorusNeighborhood.collarWidth]
  refine ⟨W, hW, inferInstance, A, hA, hI, c, fun p h1 h2 => hsrc ⟨by rw [hcw]; exact h1, by rw [hcw]; exact h2⟩, hval⟩

end Poincare4D.ThreeStageSmoothAtlasAudit

#print axioms Poincare4D.ThreeStageSmoothAtlas.kinkPlumbing_holds
#print axioms Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_plumbing_transition
#print axioms Poincare4D.ThreeStageSmoothAtlas.blockAtlas_holds
#print axioms Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_block_atlas
#print axioms Poincare4D.ThreeStageSmoothAtlas.depthOneMarkedAtlas_holds
#print axioms Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_marked_chart
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for n in #[`Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_plumbing_transition,
      `Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_block_atlas,
      `Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_marked_chart] do
    let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Invalid exact raw consumer {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "KINK_PLUMBING_BLOCK_ATLAS_MARKED_CHART_EXACT_RAW_CONSUMERS_PASS"
