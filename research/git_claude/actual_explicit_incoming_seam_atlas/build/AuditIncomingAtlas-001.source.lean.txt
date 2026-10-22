import IncomingAtlas
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.ActualSameSeamMeridianNextSpec.explicitIncomingAtlasTarget, `ExplicitIncomingAtlasTarget),
    (`Poincare4D.ActualSameSeamMeridianNextSpec.explicitIncomingFootprint, `ExplicitIncomingAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.saSet, `SeamAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.saFamily, `SeamAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.seam_mem_saSet, `SeamAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.LocalFamily, `LocalAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.lChartDiffeo_apply, `LocalAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.blockFamily, `BlockAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.isClosed_lowSpine, `MarkedAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.gMap_markFwd, `MarkedAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.markFwd_wSrc, `MarkedAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.markIndex, `MarkedAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.halfCollar_exists, `HalfCollar),
    (`Poincare4D.ThreeStageSmoothAtlas.outsideArcFormula_holds, `SeamFormula),
    (`Poincare4D.ThreeStageSmoothAtlas.parentCoord, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.childCoord, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.jPolar, `JunctionTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.halfball, `JunctionOpen),
    (`Poincare4D.ThreeStageSmoothAtlas.lower_eq_cell, `KinkCharts),
    (`Poincare4D.ThreeStageSmoothAtlas.annulusMark, `SmoothAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.blockInterior, `SmoothAtlasTarget),
    (`Poincare4D.ThreeStageMeridian.lowSpine, `ThreeStageMeridianTarget),
    (`Poincare4D.ThreeStageMeridian.threeStagePrefix, `ThreeStageMeridianTarget),
    (`Poincare4D.TorusNeighborhood.innerOpenPoint, `TorusNeighborhoodTarget),
    (`Poincare4D.TorusNeighborhood.region_root_univ, `InnerChart),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockRelation),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockRelation),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.node_overlap,
      `Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.region_layer_cover,
      `Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockUnion,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient),
    (`Poincare4D.FiniteCorrectedOuterMark.correctedMark, `Poincare4D.FiniteCorrectedOuterMark),
    (`Poincare4D.CoreFramedTubeBridge.explicitAttachMap,
      `Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SameSeamMeridianTarget, `ExplicitIncomingAtlasTarget, `IncomingQuotient,
    `IncomingSeamChart, `IncomingCrossing, `IncomingCrossingAtlas, `IncomingJunctionChart, `IncomingJunctionOpen,
    `IncomingCompat, `IncomingAtlas]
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
  let some ci := env.find? `Poincare4D.ActualSameSeamMeridianNextSpec.explicitIncomingAtlas_holds
    | throwError "Missing proof"
  unless ci.type == mkConst `Poincare4D.ActualSameSeamMeridianNextSpec.explicitIncomingAtlasTarget do
    throwError "explicitIncomingAtlas_holds does not have the frozen target type"
  -- transitive closure: no nullity, filling, depth-zero meridian or signed-line result is consumed
  let forbidden : Array Name := #[`Poincare4D.ThreeStageMeridian.depthTwoLoop_null,
    `Poincare4D.ThreeStageMeridian.child_lineLoop_null, `Poincare4D.ThreeStageMeridian.longitudeAt,
    `Poincare4D.ThreeStageMeridian.longitudeNull_holds, `Poincare4D.ThreeStageMeridian.lemma41_meridian_filling,
    `Poincare4D.DistinguishedTorus.wLoop_null_base, `Poincare4D.DistinguishedTorus.torusPi1Zero_holds,
    `Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoContractionInSeam_holds,
    `Poincare4D.ActualCassonMarkedNullityNextSpec.interiorChildLineNullity_holds,
    `Poincare4D.ActualCassonMarkedNullityNextSpec.originalCutStartsInSeam_holds]
  for f in forbidden do
    unless env.contains f do throwError "Forbidden-name check list is stale: {f}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualSameSeamMeridianNextSpec.explicitIncomingAtlas_holds]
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
  let usedBy (n : Name) : CommandElabM (Array Name) := do
    match env.find? n with
    | some (.thmInfo v) => pure v.value.getUsedConstants
    | some (.defnInfo v) => pure v.value.getUsedConstants
    | _ => throwError "Missing proof body {n}"
  let I := `Poincare4D.ThreeStageSmoothAtlas.Incoming
  for (p, c) in #[
      (I ++ `isOpen_seam_design, `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff),
      (I ++ `isOpen_seam_design, `Poincare4D.CassonDesignRealization.ArbitraryTree.node_overlap),
      (I ++ `isOpen_seam_design, `Poincare4D.TorusNeighborhood.region_root_univ),
      (I ++ `isOpen_seam_blockUnion, I ++ `isOpen_seam_design),
      (I ++ `seam_agree, `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam),
      (I ++ `eam_seamPoint, `Poincare4D.ThreeStageSmoothAtlas.outsideArcFormula_holds),
      (I ++ `halfCollarData_exists, `Poincare4D.ThreeStageSmoothAtlas.halfCollar_exists),
      (I ++ `jSeam_agree, `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam),
      (I ++ `jNhd_slice, `Poincare4D.ThreeStageSmoothAtlas.halfball),
      (I ++ `jNhd_slice, I ++ `isOpen_seam_blockUnion),
      (I ++ `isOpenEmbedding_nMap0, I ++ `isOpen_blockIn_zero_image),
      (I ++ `isOpen_nRsrc, `Poincare4D.ThreeStageSmoothAtlas.isClosed_lowSpine),
      (I ++ `isOpenEmbedding_nMapR, `Poincare4D.ThreeStageSmoothAtlas.isClosed_lowSpine),
      (I ++ `old_new_ne, I ++ `big_ne_local),
      (I ++ `old_new_ne, `Poincare4D.ThreeStageSmoothAtlas.explicitAttachMap_ne_correctedMark),
      (I ++ `compat_old_new, I ++ `old_new_ne),
      (I ++ `compat_old_new, I ++ `compat_v_seam),
      (I ++ `compat_old_new, I ++ `compat_v_cross),
      (I ++ `compat_old_new, I ++ `compat_child),
      (I ++ `compat_new_new, I ++ `compat_jj),
      (I ++ `compat_new_new, I ++ `compat_root_seam),
      (I ++ `compat_new_new, I ++ `compat_par),
      (I ++ `ieFamily, `Poincare4D.ThreeStageSmoothAtlas.saFamily),
      (I ++ `ieFamily, I ++ `compat_old_new),
      (I ++ `ieFamily, I ++ `compat_new_new),
      (I ++ `footprint_sub, I ++ `jChart_cover),
      (I ++ `footprint_sub, I ++ `seamChart_cover),
      (I ++ `footprint_sub, I ++ `centre_mem),
      (I ++ `incl_smooth, `Poincare4D.ThreeStageSmoothAtlas.lChartDiffeo_apply),
      (`Poincare4D.ActualSameSeamMeridianNextSpec.explicitIncomingAtlas_holds, I ++ `ieFamily),
      (`Poincare4D.ActualSameSeamMeridianNextSpec.explicitIncomingAtlas_holds, I ++ `incl_smooth),
      (`Poincare4D.ActualSameSeamMeridianNextSpec.explicitIncomingAtlas_holds, I ++ `footprint_sub),
      (`Poincare4D.ActualSameSeamMeridianNextSpec.explicitIncomingAtlas_holds, `Poincare4D.ThreeStageSmoothAtlas.gMap_markFwd),
      (`Poincare4D.ActualSameSeamMeridianNextSpec.explicitIncomingAtlas_holds, `Poincare4D.ThreeStageSmoothAtlas.lIsManifold)] do
    unless (← usedBy p).contains c do throwError "{p} does not consume {c}"
  for c in #[`Poincare4D.ThreeStageSmoothAtlas.chartedSpaceOf, `Poincare4D.ThreeStageSmoothAtlas.isManifoldOf] do
    if (← usedBy `Poincare4D.ActualSameSeamMeridianNextSpec.explicitIncomingAtlas_holds).contains c then
      throwError "explicitIncomingAtlas_holds unexpectedly consumes the global-transition {c}"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "EXPLICIT_INCOMING_ATLAS_PROVED_EXACT_FROZEN_TYPE"
  liftIO <| IO.println "NO_NULLITY_FILLING_DEPTH_ZERO_MERIDIAN_OR_SIGNED_LINE_RESULT_IN_TRANSITIVE_CLOSURE"
  liftIO <| IO.println "SAME_SEAM_MERIDIAN_NULLITY_DETECTOR_RANGE_CONTROLLED_CONTRACTION_NATIVE_CUT_OPEN_NOT_CLAIMED"
  liftIO <| IO.println "INCOMING_ATLAS_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualIncomingAtlasAudit

open scoped Manifold ContDiff
open Poincare4D.ThreeStageSmoothAtlas
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open Poincare4D.ThreeStageMeridian (ThreeStageLowSpineComplement)

/-- **Exact raw consumer**, with the footprint written out literally. For the ORIGINAL `T`, `hT` and depth-one `v`:
ONE open `W` of the ORIGINAL complement containing
- the old seam footprint `saSet T v`;
- every non-boundary point of the ROOT block `(T.children 0 v).1`;
- every ORIGINAL incoming corrected seam point `blockIn T 1 v (correctedMark a)` with `‖n‖ < normalRadius`.
It carries a `C^∞` half-space atlas with every point interior; the old seam atlas includes smoothly; and the SAME
marked annulus charts satisfy the pointwise `innerOpenPoint` law. -/
theorem exact_raw_incoming_atlas (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
    (hT : Poincare4D.CoreCassonTarget.NoTerminalVertices T) (v : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 1) :
    ∃ W : Set (ThreeStageLowSpineComplement T), IsOpen W ∧
      (∀ x : ThreeStageLowSpineComplement T, x ∈ saSet T v → x ∈ W) ∧
      (∀ (x : ThreeStageLowSpineComplement T) (p : Poincare4D.FiniteKinkPlumbing.Space (T.sign 0 (T.children 0 v).1)),
        p ∈ blockInterior (T.sign 0 (T.children 0 v).1) → x.val = blockIn T 0 (T.children 0 v).1 p → x ∈ W) ∧
      (∀ (x : ThreeStageLowSpineComplement T) (a : Poincare4D.FiniteKinkPorts.OuterTorus (T.kinkCount 1 v)),
        ‖(a.2 : ℂ)‖ < Poincare4D.GlobalSelfPlumbing.normalRadius →
        x.val = blockIn T 1 v (Poincare4D.FiniteCorrectedOuterMark.correctedMark (T.sign 1 v) a) → x ∈ W) ∧
      ∃ hsub : saSet T v ⊆ W,
        ∃ A : ChartedSpace (EuclideanHalfSpace 4) W,
          @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ W _ A ∧
          (∀ x : W, @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _ A x) ∧
          (letI := A
           letI := lChartedSpace (saFamily T v)
           ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (fun x : saSet T v => (⟨x.val, hsub x.property⟩ : W))) ∧
          ∀ k : Fin (T.kinkCount 1 v),
            ∃ c : @PartialDiffeomorph ℝ _ Poincare4D.GlobalSelfPlumbing.Ambient _ _ (EuclideanSpace ℝ (Fin 4)) _ _
                Poincare4D.GlobalSelfPlumbing.Ambient _ (EuclideanHalfSpace 4) _
                𝓘(ℝ, Poincare4D.GlobalSelfPlumbing.Ambient) (𝓡∂ 4) Poincare4D.GlobalSelfPlumbing.Ambient _ _ W _ A ∞,
              annulus (Poincare4D.TorusNeighborhood.collarWidth / 2) ⊆ c.source ∧
              ∀ (p : Poincare4D.GlobalSelfPlumbing.Ambient)
                (hp : p ∈ annulus (Poincare4D.TorusNeighborhood.collarWidth / 2)),
                (((c.toPartialEquiv p : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
                  Poincare4D.TorusNeighborhood.innerOpenPoint T v k (annulusMark p hp) := by
  obtain ⟨W, hW, hfp, hsub, A, hM, hI, hinc, hmark⟩ :=
    Poincare4D.ActualSameSeamMeridianNextSpec.explicitIncomingAtlas_holds T hT v
  exact ⟨W, hW, fun x hx => hfp (Or.inl (Or.inl hx)), fun x p hp hx => hfp (Or.inl (Or.inr ⟨p, hp, hx⟩)),
    fun x a ha hx => hfp (Or.inr ⟨a, ha, hx⟩), hsub, A, hM, hI, hinc, hmark⟩

end Poincare4D.ActualIncomingAtlasAudit

#print axioms Poincare4D.ActualSameSeamMeridianNextSpec.explicitIncomingAtlas_holds
#print axioms Poincare4D.ActualIncomingAtlasAudit.exact_raw_incoming_atlas
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.ActualIncomingAtlasAudit.exact_raw_incoming_atlas
  let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw consumer {n}"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  match ci with
  | .thmInfo v =>
    unless v.value.getUsedConstants.contains `Poincare4D.ActualSameSeamMeridianNextSpec.explicitIncomingAtlas_holds do
      throwError "Consumer does not consume explicitIncomingAtlas_holds"
  | _ => throwError "Consumer is not a theorem"
  liftIO <| IO.println "INCOMING_ATLAS_EXACT_RAW_CONSUMER_PASS"
