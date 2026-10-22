import LocalArcCrossing
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.ThreeStageSmoothAtlas.localArcCrossingTarget, `LocalArcCrossingTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.crossSrc, `LocalArcCrossingTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.crossParent, `LocalArcCrossingTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.crossParentInv, `LocalArcCrossingTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.childInvL, `LocalArcCrossingTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.localArcHalfCollarTarget, `HalfCollarTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.collarReal, `HalfCollarTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.collarInv, `HalfCollarTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.localArcHalfCollar_holds, `HalfCollar),
    (`Poincare4D.ThreeStageSmoothAtlas.cda_collarReal, `HalfCollar),
    (`Poincare4D.ThreeStageSmoothAtlas.childCoord, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.seamDelta, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.seamAtlasTarget, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.isOpen_seam_blockUnion, `SeamQuotient),
    (`Poincare4D.ThreeStageSmoothAtlas.child_base_mem, `SeamChart),
    (`Poincare4D.ThreeStageSmoothAtlas.isOpen_outside_set, `SeamChart),
    (`Poincare4D.ThreeStageSmoothAtlas.child_ne_parent, `OutsideSeamAtlas),
    (`Poincare4D.ThreeStageMeridian.depth2_mem, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.child_mem, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.local_not_core, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.lowSpine, `ThreeStageMeridianTarget),
    (`Poincare4D.FiniteCorrectedOuterMark.correctedMark, `Poincare4D.FiniteCorrectedOuterMark),
    (`Poincare4D.CoreFramedTubeBridge.explicitAttachMap,
      `Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockRelation),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient),
    (`Poincare4D.FiniteNormalGerms.localChart, `Poincare4D.FiniteNormalCharts),
    (`Poincare4D.FiniteNormalGerms.outsideChart, `Poincare4D.FiniteNormalCharts),
    (`Poincare4D.KinkyPlumbing.closedPlumbingHomeomorph, `Poincare4D.KinkyPlumbing)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`LocalArcCrossingTarget, `LocalArcCrossingCoords, `LocalArcCrossing]
  let required : Array Name := #[`Poincare4D.ThreeStageSmoothAtlas.childInvL_childCoord,
    `Poincare4D.ThreeStageSmoothAtlas.childCoord_childInvL, `Poincare4D.ThreeStageSmoothAtlas.contDiffOn_childInvL,
    `Poincare4D.ThreeStageSmoothAtlas.halfCollarData_exists, `Poincare4D.ThreeStageSmoothAtlas.cm_seamA,
    `Poincare4D.ThreeStageSmoothAtlas.eam_seamA, `Poincare4D.ThreeStageSmoothAtlas.cross_seam_agree,
    `Poincare4D.ThreeStageSmoothAtlas.continuous_crossChart, `Poincare4D.ThreeStageSmoothAtlas.injective_crossChart,
    `Poincare4D.ThreeStageSmoothAtlas.isOpenMap_crossChart, `Poincare4D.ThreeStageSmoothAtlas.isOpenEmbedding_crossChart,
    `Poincare4D.ThreeStageSmoothAtlas.crossChart_mem, `Poincare4D.ThreeStageSmoothAtlas.localArcCrossing_holds]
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
  let some ci := env.find? `Poincare4D.ThreeStageSmoothAtlas.localArcCrossing_holds | throwError "Missing proof"
  unless ci.type == mkConst `Poincare4D.ThreeStageSmoothAtlas.localArcCrossingTarget do
    throwError "localArcCrossing_holds does not have the frozen target type"
  let usedBy (n : Name) : CommandElabM (Array Name) := do
    match env.find? n with
    | some (.thmInfo v) => pure v.value.getUsedConstants
    | some (.defnInfo v) => pure v.value.getUsedConstants
    | _ => throwError "Missing proof body {n}"
  -- the SAME half-collar witnesses, the ORIGINAL seam relation, the ORIGINAL quotient openness and spine facts
  for (p, c) in #[
      (`Poincare4D.ThreeStageSmoothAtlas.halfCollarData_exists,
        `Poincare4D.ThreeStageSmoothAtlas.localArcHalfCollar_holds),
      (`Poincare4D.ThreeStageSmoothAtlas.localArcCrossing_holds,
        `Poincare4D.ThreeStageSmoothAtlas.halfCollarData_exists),
      (`Poincare4D.ThreeStageSmoothAtlas.localArcCrossing_holds,
        `Poincare4D.ThreeStageSmoothAtlas.isOpenEmbedding_crossChart),
      (`Poincare4D.ThreeStageSmoothAtlas.cross_seam_agree,
        `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam),
      (`Poincare4D.ThreeStageSmoothAtlas.isOpenMap_crossChart, `Poincare4D.ThreeStageSmoothAtlas.isOpen_seam_blockUnion),
      (`Poincare4D.ThreeStageSmoothAtlas.isOpenMap_crossChart, `Poincare4D.ThreeStageSmoothAtlas.isOpen_childCoord_imageL),
      (`Poincare4D.ThreeStageSmoothAtlas.crossChart_mem, `Poincare4D.ThreeStageMeridian.local_not_core),
      (`Poincare4D.ThreeStageSmoothAtlas.crossChart_mem, `Poincare4D.ThreeStageMeridian.child_mem),
      (`Poincare4D.ThreeStageSmoothAtlas.crossChart_mem, `Poincare4D.ThreeStageMeridian.depth2_mem),
      (`Poincare4D.ThreeStageSmoothAtlas.injective_crossChart, `Poincare4D.ThreeStageSmoothAtlas.child_ne_parent),
      (`Poincare4D.ThreeStageSmoothAtlas.injective_crossChart, `Poincare4D.ThreeStageSmoothAtlas.childInvL_childCoord)] do
    unless (← usedBy p).contains c do throwError "{p} does not consume {c}"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "LOCAL_ARC_CROSSING_CHART_PROVED_EXACT_FROZEN_TYPE"
  liftIO <| IO.println "JUNCTIONS_SEAM_ATLAS_NULLITY_MAIN_TARGET_OPEN_NOT_CLAIMED"
  liftIO <| IO.println "LOCAL_ARC_CROSSING_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ThreeStageSmoothAtlasAudit

open scoped ContDiff
open Poincare4D.ThreeStageSmoothAtlas
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)

/-- **Exact raw consumer.** Over ORIGINAL data only, there is an open embedding of a raw box
`{(Re x, ζ) ∈ V, |Im x| < ε}` into the ORIGINAL quotient, with range in `T₃ − C₁₋₂`, such that:
- every point with `Im x = 0` is simultaneously the child's ORIGINAL corrected mark and the parent's ORIGINAL
  attaching map, for the SAME parameter `(circleCoordinate.symm (Re x), (normalRadius/δ)ζ)`;
- the centre is in the box;
- the parent side is the original CP3 `localChart` at a `C^∞` coordinate map with open image and `C^∞` left
  inverse. -/
theorem exact_raw_local_arc_crossing (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
    (w : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 2) (τ₀ : ℝ) (ζ₀ : ℂ) (hτ : 0 < τ₀ ∧ τ₀ < 1 / 2)
    (hζ : ‖ζ₀‖ < ExplicitFiniteGeneratorTubes.radius (T.sign 1 (T.children 1 w).1) (T.children 1 w).2) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ V : Set (ℝ × ℂ), IsOpen V ∧ (τ₀, ζ₀) ∈ V ∧
      ∃ Ψ : {q : ℂ × ℂ | (q.1.re, q.2) ∈ V ∧ |q.1.im| < ε} → BlockUnion T,
        Topology.IsOpenEmbedding Ψ ∧
        (∀ q, Ψ q ∈ Poincare4D.ThreeStageMeridian.threeStagePrefix T \ Poincare4D.ThreeStageMeridian.lowSpine T) ∧
        (∀ q : {q : ℂ × ℂ | (q.1.re, q.2) ∈ V ∧ |q.1.im| < ε}, (q : ℂ × ℂ).1.im = 0 →
          ∃ a : Poincare4D.FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
            a.1 = (Poincare4D.FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
              (((q : ℂ × ℂ).1.re : ℝ) : DifferentialGeometry.Topology.loopCircle) ∧
            (a.2 : ℂ) = (Poincare4D.GlobalSelfPlumbing.normalRadius /
              ExplicitFiniteGeneratorTubes.radius (T.sign 1 (T.children 1 w).1) (T.children 1 w).2) • (q : ℂ × ℂ).2 ∧
            Ψ q = blockIn T 2 w (Poincare4D.FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a) ∧
            Ψ q = blockIn T 1 (T.children 1 w).1 (Poincare4D.CoreFramedTubeBridge.explicitAttachMap
              (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w) (T.children 1 w).2 a)) ∧
        ((τ₀ : ℂ), ζ₀) ∈ {q : ℂ × ℂ | (q.1.re, q.2) ∈ V ∧ |q.1.im| < ε} ∧
        ∃ F : ℂ × ℂ → Poincare4D.GlobalSelfPlumbing.Ambient, ∃ G : Poincare4D.GlobalSelfPlumbing.Ambient → ℂ × ℂ,
          ContDiffOn ℝ ∞ F ({q : ℂ × ℂ | (q.1.re, q.2) ∈ V ∧ |q.1.im| < ε} ∩ {q | q.1.im < 0}) ∧
          IsOpen (F '' ({q : ℂ × ℂ | (q.1.re, q.2) ∈ V ∧ |q.1.im| < ε} ∩ {q | q.1.im < 0})) ∧
          ContDiffOn ℝ ∞ G (F '' ({q : ℂ × ℂ | (q.1.re, q.2) ∈ V ∧ |q.1.im| < ε} ∩ {q | q.1.im < 0})) ∧
          (∀ q ∈ {q : ℂ × ℂ | (q.1.re, q.2) ∈ V ∧ |q.1.im| < ε} ∩ {q | q.1.im < 0}, G (F q) = q) ∧
          ∀ q : {q : ℂ × ℂ | (q.1.re, q.2) ∈ V ∧ |q.1.im| < ε}, (q : ℂ × ℂ).1.im < 0 →
            ∃ h : F q ∈ Poincare4D.GlobalPlumbingInteriorCharts.localSource,
              Ψ q = blockIn T 1 (T.children 1 w).1
                (Poincare4D.FiniteNormalGerms.localChart (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 ⟨_, h⟩) := by
  obtain ⟨ε, hε, V, hV, hV0, -, c₁, c₂, Ψ, hΨ, hmem, -, hlt, -, hseam, ⟨hc, -⟩, hF, hFo, hG, hGl, -⟩ :=
    localArcCrossing_holds T w τ₀ ζ₀ hτ hζ
  exact ⟨ε, hε, V, hV, hV0, Ψ, hΨ, hmem, hseam, hc, _, _, hF, hFo, hG, hGl, hlt⟩

end Poincare4D.ThreeStageSmoothAtlasAudit

#print axioms Poincare4D.ThreeStageSmoothAtlas.localArcCrossing_holds
#print axioms Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_local_arc_crossing
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_local_arc_crossing
  let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw consumer {n}"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  match ci with
  | .thmInfo v =>
    unless v.value.getUsedConstants.contains `Poincare4D.ThreeStageSmoothAtlas.localArcCrossing_holds do
      throwError "Consumer does not consume localArcCrossing_holds"
  | _ => throwError "Consumer is not a theorem"
  liftIO <| IO.println "LOCAL_ARC_CROSSING_EXACT_RAW_CONSUMER_PASS"
