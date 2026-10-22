import SurgeryInput
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.TorusNeighborhood.requestedFormulaDefect, `TorusNeighborhoodTarget),
    (`Poincare4D.TorusNeighborhood.collarTarget, `TorusNeighborhoodTarget),
    (`Poincare4D.TorusNeighborhood.innerProductTarget, `TorusNeighborhoodTarget),
    (`Poincare4D.TorusNeighborhood.innerChartTarget, `TorusNeighborhoodTarget),
    (`Poincare4D.TorusNeighborhood.innerPi1ZeroTarget, `TorusNeighborhoodTarget),
    (`Poincare4D.TorusNeighborhood.torusSurgeryInputTarget, `TorusNeighborhoodTarget),
    (`Poincare4D.TorusNeighborhood.collarPoint, `TorusNeighborhoodTarget),
    (`Poincare4D.ThreeStageMeridian.childTor, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.ThreeStageLowSpineComplement, `ThreeStageMeridianTarget),
    (`Poincare4D.DistinguishedTorus.torusPi1ZeroTarget, `DistinguishedTorusTarget),
    (`Poincare4D.DistinguishedTorus.torusPi1Zero_holds, `TorusLoops),
    (`Poincare4D.DistinguishedTorus.isEmbedding_blockIn, `TorusEmbedding),
    (`Poincare4D.FiniteNormalGerms.isOpenEmbedding_localChart, `Poincare4D.FiniteNormalCharts),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.node_overlap,
      `Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.region_layer_cover,
      `Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TorusNeighborhoodTarget, `TorusCollar, `InnerChart, `SurgeryInput]
  let required : Array Name := #[`Poincare4D.TorusNeighborhood.requestedFormulaDefect_holds,
    `Poincare4D.TorusNeighborhood.collar_holds, `Poincare4D.TorusNeighborhood.innerProduct_holds,
    `Poincare4D.TorusNeighborhood.collarHomotopy_slice_isClosedEmbedding,
    `Poincare4D.TorusNeighborhood.collarPoint_mem, `Poincare4D.TorusNeighborhood.collarPoint_injective,
    `Poincare4D.TorusNeighborhood.isOpen_nodeBlock_image, `Poincare4D.TorusNeighborhood.isOpen_blockIn_image,
    `Poincare4D.TorusNeighborhood.annulusHomeomorph, `Poincare4D.TorusNeighborhood.chart_not_boundary,
    `Poincare4D.TorusNeighborhood.innerChart_holds, `Poincare4D.TorusNeighborhood.innerPi1Zero_holds,
    `Poincare4D.TorusNeighborhood.torusSurgeryInput_holds]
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
  for (p, t) in #[(`Poincare4D.TorusNeighborhood.requestedFormulaDefect_holds, `Poincare4D.TorusNeighborhood.requestedFormulaDefect),
      (`Poincare4D.TorusNeighborhood.collar_holds, `Poincare4D.TorusNeighborhood.collarTarget),
      (`Poincare4D.TorusNeighborhood.innerProduct_holds, `Poincare4D.TorusNeighborhood.innerProductTarget),
      (`Poincare4D.TorusNeighborhood.innerChart_holds, `Poincare4D.TorusNeighborhood.innerChartTarget),
      (`Poincare4D.TorusNeighborhood.innerPi1Zero_holds, `Poincare4D.TorusNeighborhood.innerPi1ZeroTarget),
      (`Poincare4D.TorusNeighborhood.torusSurgeryInput_holds, `Poincare4D.TorusNeighborhood.torusSurgeryInputTarget)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "{p} does not have the frozen target type {t}"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "DEFECT_COLLAR_CP1_CP2_PI1_SURGERY_INPUT_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "TORUS_NEIGHBORHOOD_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.TorusNeighborhoodAudit

open Poincare4D.TorusNeighborhood
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- Exact raw consumer of CP1. In the actual quotient there is a closed embedding of
`(Circle × Circle) × closedBall 0 (δ/4)` into `threeStagePrefix \ lowSpine`, given by raw local patch points with
realization `((normalRadius − δ/2 + t₁) • u₁, (faceRadius + t₂) • u₂)`. An actual homotopy staying in
`threeStagePrefix \ lowSpine` runs from the raw `childTor` torus to its zero section. -/
theorem exact_raw_inner_product (T : LevelTree) (hT : Poincare4D.CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) :
    Topology.IsClosedEmbedding (innerClosedPoint T v j) ∧
      (∀ p, innerClosedPoint T v j p ∈ Poincare4D.ThreeStageMeridian.threeStagePrefix T \
        Poincare4D.ThreeStageMeridian.lowSpine T) ∧
      ∃ H : C(unitInterval × (Circle × Circle), BlockUnion T),
        (∀ p, H p ∈ Poincare4D.ThreeStageMeridian.threeStagePrefix T \ Poincare4D.ThreeStageMeridian.lowSpine T) ∧
        (∀ u, H (0, u) = blockIn T 1 v (Poincare4D.FiniteKinkPlumbing.localInclusion (T.sign 1 v) j
          (Poincare4D.ThreeStageMeridian.circlePatch (T.sign 1 v j) u))) ∧
        ∀ u, H (1, u) = innerTorPoint T v j u := by
  obtain ⟨h1, h2, -, H, h3, h4, h5⟩ := innerProduct_holds T hT v j
  exact ⟨h1, h2, H, h3, h4, h5⟩

/-- Exact raw consumer of CP2. In the actual quotient, the raw map
`(u, t) ↦ blockIn (localInclusion j (patch with realization ((normalRadius − δ/2 + t₁) u₁, (faceRadius + t₂) u₂)))`
on `(Circle × Circle) × ball 0 (δ/2)` is an OPEN embedding into `BlockUnion T`, and its values lie in
`threeStagePrefix \ lowSpine`. -/
theorem exact_raw_inner_chart (T : LevelTree) (hT : Poincare4D.CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) :
    Topology.IsOpenEmbedding (innerOpenPoint T v j) ∧
      ∀ p, innerOpenPoint T v j p ∈ Poincare4D.ThreeStageMeridian.threeStagePrefix T \
        Poincare4D.ThreeStageMeridian.lowSpine T := by
  obtain ⟨h1, h2, -⟩ := innerChart_holds T hT v j
  exact ⟨h1, h2⟩

end Poincare4D.TorusNeighborhoodAudit

#print axioms Poincare4D.TorusNeighborhood.requestedFormulaDefect_holds
#print axioms Poincare4D.TorusNeighborhood.collar_holds
#print axioms Poincare4D.TorusNeighborhood.innerProduct_holds
#print axioms Poincare4D.TorusNeighborhood.innerChart_holds
#print axioms Poincare4D.TorusNeighborhood.innerPi1Zero_holds
#print axioms Poincare4D.TorusNeighborhood.torusSurgeryInput_holds
#print axioms Poincare4D.TorusNeighborhoodAudit.exact_raw_inner_chart
#print axioms Poincare4D.TorusNeighborhoodAudit.exact_raw_inner_product
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for n in #[`Poincare4D.TorusNeighborhoodAudit.exact_raw_inner_product,
      `Poincare4D.TorusNeighborhoodAudit.exact_raw_inner_chart] do
    let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Invalid exact raw consumer {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "INNER_PRODUCT_INNER_CHART_EXACT_RAW_CONSUMERS_PASS"
