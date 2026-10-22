import SeamFormula
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.ThreeStageSmoothAtlas.outsideArcFormulaTarget, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.gammaJacobianTarget, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.outsideArcSeamChartTarget, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.seamAtlasTarget, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.actualSmoothAtlasTarget, `SmoothAtlasTarget),
    (`Poincare4D.CoreFramedTubeBridge.explicitAttachMap,
      `Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment),
    (`Poincare4D.ExplicitFiniteGeneratorTubes.tube, `Poincare4D.ExplicitFiniteGeneratorTubes),
    (`Poincare4D.ExplicitFiniteGeneratorTubes.coordinateLift_spec, `Poincare4D.ExplicitFiniteGeneratorTubes),
    (`Poincare4D.ExplicitProtectedTube.tube_apply, `Poincare4D.ExplicitProtectedTube),
    (`Poincare4D.BoundaryPeriodicFamily.periodicFamily, `Poincare4D.BoundaryPeriodicFamily),
    (`Poincare4D.BoundaryPeriodicFamily.faces_one, `Poincare4D.BoundaryPeriodicFamily),
    (`Poincare4D.BoundaryPeriodicOutside.gamma, `Poincare4D.BoundaryPeriodicOutside),
    (`Poincare4D.BoundaryPeriodicOutside.contDiff_gamma, `Poincare4D.BoundaryPeriodicOutside),
    (`Poincare4D.ParametricCirclePasting.closedPath, `Poincare4D.ParametricCirclePasting),
    (`Poincare4D.FiniteKinkGeneratorTubes.oldMap_outside, `Poincare4D.FiniteCommonGeneratorBlocks),
    (`Poincare4D.FiniteKinkGeneratorTubes.actualMap_outside, `Poincare4D.FiniteCommonGeneratorBlocks),
    (`Poincare4D.FiniteCorrectedOuterMark.correctedMark, `Poincare4D.FiniteCorrectedOuterMark),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockRelation)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SeamTarget, `SeamJacobian, `SeamFormula]
  let required : Array Name := #[`Poincare4D.ThreeStageSmoothAtlas.jac_pos,
    `Poincare4D.ThreeStageSmoothAtlas.jac_eq, `Poincare4D.ThreeStageSmoothAtlas.fderiv_gamma_isInvertible,
    `Poincare4D.ThreeStageSmoothAtlas.gamma_mem_corridor, `Poincare4D.ThreeStageSmoothAtlas.periodicFamily_outside,
    `Poincare4D.ThreeStageSmoothAtlas.gammaJacobian_holds, `Poincare4D.ThreeStageSmoothAtlas.outsideArcFormula_holds]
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
  for (p, t) in #[(`Poincare4D.ThreeStageSmoothAtlas.gammaJacobian_holds,
      `Poincare4D.ThreeStageSmoothAtlas.gammaJacobianTarget),
      (`Poincare4D.ThreeStageSmoothAtlas.outsideArcFormula_holds,
        `Poincare4D.ThreeStageSmoothAtlas.outsideArcFormulaTarget)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "{p} does not have the frozen target type {t}"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "SEAM_LEAVES_GAMMA_JACOBIAN_OUTSIDE_ARC_FORMULA_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "SEAM_CHART_AND_SEAM_ATLAS_TARGETS_OPEN_NOT_CLAIMED"
  liftIO <| IO.println "SEAM_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ThreeStageSmoothAtlasAudit

open Poincare4D.ThreeStageSmoothAtlas
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected

/-- Exact raw consumer: on the ORIGINAL quotient, for every depth-2 vertex `w` and every corrected seam point
over the outside arc, the child's corrected mark equals the parent's outside point with the raw coordinates
`(4k + gamma(2 − 2τ, Re ζ), normalRadius · exp(i·normalAngle(2 − 2τ, Re ζ, Im ζ)))`, where
`ζ = (δ/normalRadius)·n`. The proof uses the original edge `Edge.seam` and the proved formula. -/
theorem exact_raw_seam_outside_formula (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
    (w : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 2) (τ : ℝ) (hτ : τ ∈ Set.Icc (1 / 2 : ℝ) 1)
    (nn : Metric.closedBall (0 : ℂ) Poincare4D.GlobalSelfPlumbing.normalRadius) :
    ∃ o : Poincare4D.FiniteKinkPorts.Outside (T.kinkCount 1 (T.children 1 w).1),
      blockIn T 2 w (Poincare4D.FiniteCorrectedOuterMark.correctedMark (T.sign 2 w)
          ((Poincare4D.FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
            (τ : DifferentialGeometry.Topology.loopCircle), nn)) =
        blockIn T 1 (T.children 1 w).1 (Poincare4D.FiniteKinkPlumbing.outsideInclusion (T.sign 1 (T.children 1 w).1) o) ∧
      (o.1 : ℂ) = ((4 * ((T.children 1 w).2 : ℝ) : ℝ) : ℂ) +
        Poincare4D.BoundaryPeriodicOutside.gamma (2 - 2 * τ)
          ((ExplicitFiniteGeneratorTubes.radius (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 /
            Poincare4D.GlobalSelfPlumbing.normalRadius) • (nn : ℂ)).re ∧
      (o.2 : ℂ) = Poincare4D.GlobalSelfPlumbing.normalRadius •
        (Circle.exp (Poincare4D.BoundaryPeriodicFamily.normalAngle (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
          (2 - 2 * τ)
          ((ExplicitFiniteGeneratorTubes.radius (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 /
            Poincare4D.GlobalSelfPlumbing.normalRadius) • (nn : ℂ)).re
          ((ExplicitFiniteGeneratorTubes.radius (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 /
            Poincare4D.GlobalSelfPlumbing.normalRadius) • (nn : ℂ)).im) : ℂ) := by
  obtain ⟨o, ho, hc⟩ := outsideArcFormula_holds _ (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w)
    (T.children 1 w).2 τ hτ nn
  have hseam : blockIn T 1 (T.children 1 w).1
      (Poincare4D.CoreFramedTubeBridge.explicitAttachMap (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w)
        (T.children 1 w).2 ((Poincare4D.FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
          (τ : DifferentialGeometry.Topology.loopCircle), nn)) =
      blockIn T 2 w (Poincare4D.FiniteCorrectedOuterMark.correctedMark (T.sign 2 w)
        ((Poincare4D.FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
          (τ : DifferentialGeometry.Topology.loopCircle), nn)) :=
    Quotient.sound (Relation.EqvGen.rel _ _ (Edge.seam 1 w _))
  refine ⟨o, hseam.symm.trans (congrArg (blockIn T 1 (T.children 1 w).1) ho), ?_, ?_⟩
  · have := congrArg Prod.fst hc
    simp only [parentCoord, Complex.ofReal_re] at this
    rw [this]
    rfl
  · have := congrArg Prod.snd hc
    simp only [parentCoord, Complex.ofReal_re, Complex.ofReal_im, add_zero] at this
    exact this

end Poincare4D.ThreeStageSmoothAtlasAudit

#print axioms Poincare4D.ThreeStageSmoothAtlas.gammaJacobian_holds
#print axioms Poincare4D.ThreeStageSmoothAtlas.outsideArcFormula_holds
#print axioms Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_seam_outside_formula
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_seam_outside_formula
  let some ci := env.find? n | throwError "Missing exact raw consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "SEAM_OUTSIDE_FORMULA_EXACT_RAW_CONSUMER_PASS"
