import InteriorLine
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.ActualCassonMarkedNullityNextSpec.originalCutStartsInSeamTarget, `InteriorMarkedLineTarget),
    (`Poincare4D.ActualCassonMarkedNullityNextSpec.interiorChildLineNullityTarget, `InteriorMarkedLineTarget),
    (`Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoContractionInSeam_holds, `SeamNullity),
    (`Poincare4D.ActualSeamAtlasNullityDispatch.originalMarkedCutNullityGoal, `SeamNullityTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.saSet, `SeamAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.saMarkedChart, `SeamAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.seam_mem_saSet, `SeamAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.gMap_markFwd, `MarkedAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.annulusMark, `SmoothAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.blockInterior, `SmoothAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.localInclusion_interior_iff, `BlockAtlas),
    (`Poincare4D.ThreeStageMeridian.lineLoop_null, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.childTransport, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.childTransport_zero, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.childTransport_one, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.childTransport_track, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.seam_one, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.depthTwoLoop, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.circlePatch, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.epsZ, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.track_props, `ThreeStageMeridian),
    (`Poincare4D.ThreeStageMeridian.realization_localHomotopy, `ThreeStageMeridian),
    (`Poincare4D.ThreeStageMeridian.transportFun, `Transport),
    (`Poincare4D.ThreeStageMeridian.transport_good, `Transport),
    (`Poincare4D.ThreeStageMeridian.block_ne_outerMark, `Transport),
    (`Poincare4D.TorusNeighborhood.innerTorPoint, `TorusNeighborhoodTarget),
    (`Poincare4D.TorusNeighborhood.collarPoint, `TorusNeighborhoodTarget),
    (`Poincare4D.FiniteKinkRetraction.homotopyFun, `Poincare4D.FiniteKinkRetraction),
    (`Poincare4D.GlobalPlumbingRetraction.localHomotopy, `Poincare4D.GlobalPlumbingRetraction),
    (`Poincare4D.LocalPlumbingRetraction.coefficient, `Poincare4D.LocalPlumbingRetraction),
    (`Poincare4D.CoreFramedTubeBridge.explicitAttachMap,
      `Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockUnion,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`InteriorMarkedLineTarget, `InteriorLine]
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
  for (p, t) in #[(`Poincare4D.ActualCassonMarkedNullityNextSpec.originalCutStartsInSeam_holds,
      `Poincare4D.ActualCassonMarkedNullityNextSpec.originalCutStartsInSeamTarget),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.interiorChildLineNullity_holds,
        `Poincare4D.ActualCassonMarkedNullityNextSpec.interiorChildLineNullityTarget)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "{p} does not have the frozen target type {t}"
  -- transitive dependency closure of both proofs: no old null homotopy, no depth-zero route
  let forbidden : Array Name := #[`Poincare4D.ThreeStageMeridian.depthTwoLoop_null,
    `Poincare4D.ThreeStageMeridian.child_lineLoop_null, `Poincare4D.ThreeStageMeridian.longitudeAt,
    `Poincare4D.ThreeStageMeridian.longitudeNull_holds, `Poincare4D.ThreeStageMeridian.lemma41_meridian_filling,
    `Poincare4D.DistinguishedTorus.wLoop_null_base, `Poincare4D.DistinguishedTorus.torusPi1Zero_holds]
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualCassonMarkedNullityNextSpec.originalCutStartsInSeam_holds,
    `Poincare4D.ActualCassonMarkedNullityNextSpec.interiorChildLineNullity_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if forbidden.contains n then throwError "Transitively consumes forbidden {n}"
    if let some ci := env.find? n then
      for c in ci.type.getUsedConstants do
        unless seen.contains c do stack := stack.push c
      if let some val := ci.value? (allowOpaque := true) then
        for c in val.getUsedConstants do
          unless seen.contains c do stack := stack.push c
  liftIO <| IO.println s!"TRANSITIVE_CLOSURE\t{seen.size}"
  for c in #[`Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoContractionInSeam_holds,
      `Poincare4D.ThreeStageMeridian.lineLoop_null, `Poincare4D.ThreeStageSmoothAtlas.saMarkedChart,
      `Poincare4D.ThreeStageMeridian.transport_good, `Poincare4D.FiniteKinkRetraction.homotopyFun] do
    unless seen.contains c do throwError "Closure does not reach {c}"
  let usedBy (n : Name) : CommandElabM (Array Name) := do
    match env.find? n with
    | some (.thmInfo v) => pure v.value.getUsedConstants
    | some (.defnInfo v) => pure v.value.getUsedConstants
    | _ => throwError "Missing proof body {n}"
  for (p, c) in #[
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.saMarkedChart_apply, `Poincare4D.ThreeStageSmoothAtlas.gMap_markFwd),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.cutMap_apply,
        `Poincare4D.ActualCassonMarkedNullityNextSpec.innerOpenPoint_unit),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.cutMap, `Poincare4D.ThreeStageSmoothAtlas.saMarkedChart),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.push_circlePatch,
        `Poincare4D.ThreeStageMeridian.realization_localHomotopy),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.push_circlePatch, `Poincare4D.ThreeStageMeridian.homotopyAmbient_fst),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.push_circlePatch, `Poincare4D.ThreeStageMeridian.homotopyAmbient_snd),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.transportPoint_good, `Poincare4D.ThreeStageMeridian.transport_good),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.transportPoint_good,
        `Poincare4D.ThreeStageMeridian.block_ne_outerMark),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.pushPoint_props, `Poincare4D.ThreeStageMeridian.track_props),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.pushedTransport_zero,
        `Poincare4D.ThreeStageMeridian.childTransport_zero),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.pushedTransport_one,
        `Poincare4D.ThreeStageMeridian.childTransport_one),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.transportPoint_track,
        `Poincare4D.ThreeStageMeridian.childTransport_track),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.blockIn_attachPoint, `Poincare4D.ThreeStageMeridian.seam_one),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.cylPoint_mem_saSet,
        `Poincare4D.ThreeStageSmoothAtlas.seam_mem_saSet),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.trackLoop_null,
        `Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoContractionInSeam_holds),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.child_line_null, `Poincare4D.ThreeStageMeridian.lineLoop_null),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.child_line_null,
        `Poincare4D.ActualCassonMarkedNullityNextSpec.trackLoop_null),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.main_u, `Poincare4D.ActualCassonMarkedNullityNextSpec.torAt_one),
      (`Poincare4D.ActualCassonMarkedNullityNextSpec.interiorChildLineNullity_holds,
        `Poincare4D.ActualCassonMarkedNullityNextSpec.main_u)] do
    unless (← usedBy p).contains c do throwError "{p} does not consume {c}"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "ORIGINAL_CUT_STARTS_AND_INTERIOR_CHILD_LINE_NULLITY_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "NO_DEPTH_ZERO_OR_COMPLEMENT_VALUED_NULLITY_IN_TRANSITIVE_CLOSURE"
  liftIO <| IO.println "ORIGINAL_MARKED_CUT_NULLITY_AND_NATIVE_CUT_NULLITY_GOALS_OPEN_NOT_CLAIMED"
  liftIO <| IO.println "INTERIOR_LINE_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualInteriorLineAudit

open scoped Manifold ContDiff
open unitInterval
open Poincare4D.ThreeStageSmoothAtlas
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open Poincare4D.ThreeStageMeridian (ThreeStageLowSpineComplement)

/-- **Exact raw consumer of the first target.** ONE open `W` of the ORIGINAL complement with a `C^∞` interior
half-space atlas, and in it a marked chart from `ℂ × ℂ`. The chart's source contains the annulus, its values are the
ORIGINAL `innerOpenPoint`, and on unit pairs `((z : ℂ), (β : ℂ))` (the native cut) it is literally the ORIGINAL
`innerTorPoint T v j (z, β)`. -/
theorem exact_raw_cut_start (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
    (hT : Poincare4D.CoreCassonTarget.NoTerminalVertices T) (v : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 1)
    (j : Fin (T.kinkCount 1 v)) (β : Circle) :
    ∃ W : Set (ThreeStageLowSpineComplement T), IsOpen W ∧
      ∃ A : ChartedSpace (EuclideanHalfSpace 4) W,
        @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ W _ A ∧
        (∀ x : W, @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _ A x) ∧
        ∃ c : @PartialDiffeomorph ℝ _ (ℂ × ℂ) _ _ (EuclideanSpace ℝ (Fin 4)) _ _ (ℂ × ℂ) _
            (EuclideanHalfSpace 4) _ 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (ℂ × ℂ) _ _ W _ A ∞,
          annulus (Poincare4D.TorusNeighborhood.collarWidth / 2) ⊆ c.source ∧
          (∀ (p : ℂ × ℂ) (hp : p ∈ annulus (Poincare4D.TorusNeighborhood.collarWidth / 2)),
            (((c.toPartialEquiv p : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
              Poincare4D.TorusNeighborhood.innerOpenPoint T v j (annulusMark p hp)) ∧
          ∀ z : Circle, (((c.toPartialEquiv ((z : ℂ), (β : ℂ)) : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
            Poincare4D.TorusNeighborhood.innerTorPoint T v j (z, β) :=
  ⟨saSet T v, isOpen_saSet T v, lChartedSpace (saFamily T v), lIsManifold (saFamily T v),
    lIsInteriorPoint (saFamily T v), saMarkedChart T v hT j,
    fun _ hp => Poincare4D.ActualCassonMarkedNullityNextSpec.saMarkedChart_source T hT v j hp,
    fun _ hp => Poincare4D.ActualCassonMarkedNullityNextSpec.saMarkedChart_apply T hT v j hp,
    fun z => Poincare4D.ActualCassonMarkedNullityNextSpec.cutMap_apply T hT v j β z⟩

/-- **Exact raw consumer of the second target.** For the ORIGINAL `T`, `v`, `j`, marks `α, β` and `k = ±1`: in ONE
open `W` with the `C^∞` interior atlas, the line loop of slope `(-(if sign then -1 else 1) · k, k)` on the ORIGINAL
`innerTorPoint` is null by a continuous homotopy INTO `W`. -/
theorem exact_raw_child_line (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
    (hT : Poincare4D.CoreCassonTarget.NoTerminalVertices T) (v : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 1)
    (j : Fin (T.kinkCount 1 v)) (α β : Circle) (k : ℤ) (hk : k = 1 ∨ k = -1) :
    ∃ W : Set (ThreeStageLowSpineComplement T), IsOpen W ∧
      (∃ A : ChartedSpace (EuclideanHalfSpace 4) W,
        @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ W _ A ∧
        ∀ x : W, @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _ A x) ∧
      ∃ H : C(I × DifferentialGeometry.Topology.loopCircle, W),
        (∀ θ, (((H (0, θ) : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
          Poincare4D.TorusNeighborhood.innerTorPoint T v j
            (α * Poincare4D.FiniteOuterTorusTwist.phaseCoordinate θ ^ (-(if T.sign 1 v j then (-1 : ℤ) else 1) * k),
             β * Poincare4D.FiniteOuterTorusTwist.phaseCoordinate θ ^ k)) ∧
        ∀ θ, H (1, θ) = H (1, 0) := by
  obtain ⟨H, h0, h1⟩ :=
    Poincare4D.ActualCassonMarkedNullityNextSpec.interiorChildLineNullity_holds T hT v j α β k hk
  exact ⟨saSet T v, isOpen_saSet T v, ⟨lChartedSpace (saFamily T v), lIsManifold (saFamily T v),
    lIsInteriorPoint (saFamily T v)⟩, H, h0, h1⟩

end Poincare4D.ActualInteriorLineAudit

#print axioms Poincare4D.ActualCassonMarkedNullityNextSpec.originalCutStartsInSeam_holds
#print axioms Poincare4D.ActualCassonMarkedNullityNextSpec.interiorChildLineNullity_holds
#print axioms Poincare4D.ActualInteriorLineAudit.exact_raw_cut_start
#print axioms Poincare4D.ActualInteriorLineAudit.exact_raw_child_line
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for (n, p) in #[(`Poincare4D.ActualInteriorLineAudit.exact_raw_cut_start,
      `Poincare4D.ActualCassonMarkedNullityNextSpec.cutMap_apply),
      (`Poincare4D.ActualInteriorLineAudit.exact_raw_cut_start, `Poincare4D.ThreeStageSmoothAtlas.saMarkedChart),
      (`Poincare4D.ActualInteriorLineAudit.exact_raw_child_line,
        `Poincare4D.ActualCassonMarkedNullityNextSpec.interiorChildLineNullity_holds),
      (`Poincare4D.ActualInteriorLineAudit.exact_raw_child_line, `Poincare4D.ThreeStageSmoothAtlas.saFamily)] do
    let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Invalid exact raw consumer {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
    match ci with
    | .thmInfo v =>
      unless v.value.getUsedConstants.contains p do throwError "Consumer {n} does not consume {p}"
    | _ => throwError "Consumer {n} is not a theorem"
  liftIO <| IO.println "INTERIOR_LINE_EXACT_RAW_CONSUMERS_PASS"
