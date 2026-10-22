import IncomingMarkedCut
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  -- origin: frozen targets, supplied helpers and every consumed original declaration
  for (n,m) in #[
    (`Poincare4D.ActualIncomingNativeCutNextSpec.actualIncomingMarkedCutNullityTarget, `IncomingNativeCutTarget),
    (`Poincare4D.ActualIncomingNativeCutNextSpec.actualIncomingNativeCutNullityTarget, `IncomingNativeCutTarget),
    (`Poincare4D.ActualIncomingNativeCutNextSpec.original_longitude_nullity_in_ie, `IncomingRangeTransfer),
    (`Poincare4D.ActualIncomingNativeCutNextSpec.footprintIntoAtlas, `IncomingRangeTransfer),
    (`Poincare4D.ActualIncomingNativeCutNextSpec.native_cut_of_marked_cut, `IncomingNativeCutReduction),
    (`Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_unit, `IncomingMarkedChartConsumer),
    (`Poincare4D.ActualIncomingLongitudeRange.originalLongitudeIncomingNullityTarget_holds, `LongitudeIncomingNullity),
    (`Poincare4D.ThreeStageSmoothAtlas.Incoming.ieSet, `IncomingAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.Incoming.ieFamily, `IncomingAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.Incoming.ieMarkedChart, `IncomingAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.Incoming.footprint_sub, `IncomingAtlas),
    (`Poincare4D.ActualSameSeamMeridianNextSpec.explicitIncomingFootprint, `ExplicitIncomingAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.saSet, `SeamAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.depthOneSet, `MarkedAtlas),
    (`Poincare4D.ThreeStageSmoothAtlas.blockInterior, `SmoothAtlasTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.localInclusion_interior_iff, `BlockAtlas),
    (`Poincare4D.TorusNeighborhood.innerTorPoint, `TorusNeighborhoodTarget),
    (`Poincare4D.NativeImmersedCap.cutLoop, `ImmersedCapTarget),
    (`Poincare4D.CoreCassonTarget.NoTerminalVertices, `CandidateTargets),
    (`Poincare4D.ThreeStageMeridian.secondCoreMeridian, `ThreeStageMeridian),
    (`Poincare4D.ThreeStageMeridian.track_props, `ThreeStageMeridian),
    (`Poincare4D.ThreeStageMeridian.seamSlide, `MeridianFilling),
    (`Poincare4D.ThreeStageMeridian.slideOutside_one, `MeridianFilling),
    (`Poincare4D.ThreeStageMeridian.outerArc, `TubeMeridian),
    (`Poincare4D.ThreeStageMeridian.outerMark_eq_tube, `TubeMeridian),
    (`Poincare4D.ThreeStageMeridian.descendedAt, `TubeMeridianTarget),
    (`Poincare4D.ThreeStageMeridian.angleFamily, `TorusCommutator),
    (`Poincare4D.ThreeStageMeridian.descendedAt_face, `TorusCommutator),
    (`Poincare4D.ThreeStageMeridian.transportFun, `Transport),
    (`Poincare4D.ThreeStageMeridian.transport_good, `Transport),
    (`Poincare4D.ThreeStageMeridian.longitude_block, `Transport),
    (`Poincare4D.ThreeStageMeridian.tubeLongitude, `TransportTarget),
    (`Poincare4D.ThreeStageMeridian.longitudeAt, `LongitudeNull),
    (`Poincare4D.ThreeStageMeridian.cornerLoop_eq, `MeridianDisk),
    (`Poincare4D.ThreeStageMeridian.q_commutator, `MeridianDisk),
    (`Poincare4D.ThreeStageMeridian.sqDisp, `MeridianDisk),
    (`Poincare4D.ThreeStageMeridian.pushOff_eq_sheet, `PushoffDisk),
    (`Poincare4D.ThreeStageMeridian.sheetPoint, `PushoffDisk),
    (`Poincare4D.ThreeStageMeridian.epsZ_mul_self, `PushoffDisk),
    (`Poincare4D.ThreeStageMeridian.lineLoop, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.lineLoop_homotopic, `ChildTorus),
    (`Poincare4D.DistinguishedTorus.zLoop_null_of_line, `TorusAlgebraSplit),
    (`Poincare4D.DistinguishedTorus.merNormal, `CoordinateLoops),
    (`Poincare4D.DistinguishedTorus.faceRho, `CoordinateLoops),
    (`Poincare4D.ActualSeamAtlasNullityDispatch.pushOffInterior_holds, `SeamNullity),
    (`Poincare4D.ActualCassonMarkedNullityNextSpec.torAt, `InteriorLine),
    (`Poincare4D.ActualCassonMarkedNullityNextSpec.torAt_one, `InteriorLine),
    (`Poincare4D.ActualCassonMarkedNullityNextSpec.interiorChildLineNullity_holds, `InteriorLine),
    (`Poincare4D.FiniteCorrectedOuterMark.correctedMark, `Poincare4D.FiniteCorrectedOuterMark),
    (`Poincare4D.FiniteCorrectedOuterMark.markingTwist_normal, `Poincare4D.FiniteCorrectedOuterMark)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones: std3 only, no unsafe/partial/implementedBy
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IncomingNativeCutTarget, `IncomingRangeTransfer, `IncomingMarkedChartConsumer,
    `IncomingNativeCutReduction, `IncomingCutGeometry, `IncomingMeridian, `IncomingWGenerator, `IncomingMarkedCut]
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
  -- exact frozen target types
  let N := `Poincare4D.ActualIncomingNativeCutNextSpec
  for (p, t) in #[(N ++ `actualIncomingMarkedCutNullity_holds, N ++ `actualIncomingMarkedCutNullityTarget),
      (N ++ `actualIncomingNativeCutNullity_holds, N ++ `actualIncomingNativeCutNullityTarget)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "{p} does not have the frozen target type {t}"
  -- transitive closure: no old opaque nullity/filling witness and no boundary-reaching trap map
  let forbidden : Array Name := #[`Poincare4D.ThreeStageMeridian.lemma41_meridian_filling,
    `Poincare4D.ThreeStageMeridian.longitudeNull_holds, `Poincare4D.ThreeStageMeridian.correctedParallel_null,
    `Poincare4D.ThreeStageMeridian.seamSlide_holds, `Poincare4D.ThreeStageMeridian.tubeMeridian_holds,
    `Poincare4D.ThreeStageMeridian.torusCommutator_holds, `Poincare4D.ThreeStageMeridian.transport_holds,
    `Poincare4D.ThreeStageMeridian.depthTwoLoop_null, `Poincare4D.ThreeStageMeridian.child_lineLoop_null,
    `Poincare4D.ThreeStageMeridian.squareEnd_null, `Poincare4D.ThreeStageMeridian.cornerCommutator_null,
    `Poincare4D.ThreeStageMeridian.zEps_homotopic_wCross, `Poincare4D.ThreeStageMeridian.zCross_conj,
    `Poincare4D.ThreeStageMeridian.wCross_conj,
    `Poincare4D.DistinguishedTorus.wLoop_null_base, `Poincare4D.DistinguishedTorus.coordinateLoops_holds,
    `Poincare4D.DistinguishedTorus.torusPi1Zero_holds, `Poincare4D.DistinguishedTorus.meridianTransport,
    `Poincare4D.DistinguishedTorus.meridianTransport_one, `Poincare4D.DistinguishedTorus.faceCircle,
    `Poincare4D.DistinguishedTorus.faceCircle_one, `Poincare4D.DistinguishedTorus.transportBase,
    `Poincare4D.DistinguishedTorus.sheetBase]
  for f in forbidden do
    unless env.contains f do throwError "Forbidden-name check list is stale: {f}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[N ++ `actualIncomingMarkedCutNullity_holds, N ++ `actualIncomingNativeCutNullity_holds]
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
  -- direct consumption of the real geometric leaves
  -- the body of `p` together with its generated auxiliary proofs (`p.proof_k`, `p._proof_k`)
  let usedBy (p : Name) : CommandElabM (Array Name) := do
    let body (n : Name) : Option (Array Name) :=
      match env.find? n with
      | some (.thmInfo v) => some v.value.getUsedConstants
      | some (.defnInfo v) => some v.value.getUsedConstants
      | _ => none
    let some b := body p | throwError "Missing proof body {p}"
    let mut acc := b
    let mut todo := b.filter (fun c => p.isPrefixOf c && c != p)
    let mut done : Array Name := #[p]
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if done.contains c then continue
      done := done.push c
      if let some bc := body c then
        acc := acc ++ bc
        todo := todo ++ bc.filter (fun d => p.isPrefixOf d && !done.contains d)
    pure acc
  let M := `Poincare4D.ThreeStageMeridian
  let D := `Poincare4D.DistinguishedTorus
  for (p, c) in #[
      (N ++ `ie_of_outerMark, `Poincare4D.ThreeStageSmoothAtlas.Incoming.footprint_sub),
      (N ++ `ie_of_outerMark, `Poincare4D.FiniteCorrectedOuterMark.markingTwist_normal),
      (N ++ `ie_of_rootInterior, `Poincare4D.ThreeStageSmoothAtlas.Incoming.footprint_sub),
      (N ++ `ie_of_rootTrack, M ++ `track_props),
      (N ++ `trPoint_good, M ++ `transport_good),
      (N ++ `ieTransport, M ++ `rootBlockTrack_mem),
      (N ++ `ieTransport_track, M ++ `longitude_block),
      (N ++ `ieTransport_track, M ++ `transport_track),
      (N ++ `ieZEps_homotopic_wCross, N ++ `original_longitude_nullity_in_ie),
      (N ++ `ieZEps_homotopic_wCross, N ++ `ieTransport),
      (N ++ `ieCornerCommutator_null, M ++ `q_commutator),
      (N ++ `ieCornerCommutator_null, N ++ `ieZEps_homotopic_wCross),
      (N ++ `ieSquareEnd_null, M ++ `cornerLoop_eq),
      (N ++ `ieSquareEnd_null, N ++ `ieCornerCommutator_null),
      (N ++ `seamSlide_ie, M ++ `slideOutside_one),
      (N ++ `seamSlide_ie, N ++ `ie_of_outerMark),
      (N ++ `ieMeridian_null, M ++ `seamSlide),
      (N ++ `ieMeridian_null, N ++ `outerSlide),
      (N ++ `ieMeridian_null, M ++ `descendedAt_face),
      (N ++ `ieMeridian_null, M ++ `outerMark_eq_tube),
      (N ++ `ieMeridian_null, N ++ `ieSquareEnd_null),
      (N ++ `strictTransport_ie, `Poincare4D.ActualSeamAtlasNullityDispatch.pushOffInterior_holds),
      (N ++ `strictTransport_one, M ++ `pushOff_eq_sheet),
      (N ++ `radCircle_ie, `Poincare4D.ThreeStageSmoothAtlas.localInclusion_interior_iff),
      (N ++ `radCircle_one, `Poincare4D.ActualCassonMarkedNullityNextSpec.torAt_one),
      (N ++ `ieWLoop_null_base, N ++ `ieMeridian_null),
      (N ++ `ieWLoop_null_base, N ++ `radCircle_one),
      (N ++ `ieChildLine_null, `Poincare4D.ActualCassonMarkedNullityNextSpec.interiorChildLineNullity_holds),
      (N ++ `ieZLoop_null, D ++ `zLoop_null_of_line),
      (N ++ `ieZLoop_null, M ++ `epsZ_mul_self),
      (N ++ `actualIncomingMarkedCutNullity_holds, N ++ `ieZLoop_null),
      (N ++ `actualIncomingMarkedCutNullity_holds, N ++ `ieTor_val),
      (N ++ `actualIncomingNativeCutNullity_holds, N ++ `native_cut_of_marked_cut),
      (N ++ `actualIncomingNativeCutNullity_holds, N ++ `actualIncomingMarkedCutNullity_holds)] do
    unless (← usedBy p).contains c do throwError "{p} does not consume {c}"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "MARKED_CUT_AND_NATIVE_CUT_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "NO_OLD_OPAQUE_NULLITY_OR_BOUNDARY_TRAP_MAP_IN_TRANSITIVE_CLOSURE"
  liftIO <| IO.println "INCOMING_NATIVE_CUT_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualIncomingNativeCutAudit

open scoped Manifold ContDiff
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion)
open Poincare4D.ThreeStageMeridian (ThreeStageLowSpineComplement)

/-- **Exact raw consumer, original values.** For the ORIGINAL `T`, `hT`, depth-one `v`, kink `j` and angle `β`, the
loop `z ↦ innerTorPoint T v j (z, β)` of the ORIGINAL quotient, lifted pointwise into the SAME `ieSet T v`, is
null-homotopic as a continuous map `Circle → ieSet T v`. -/
theorem exact_raw_marked_cut (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
    (hT : Poincare4D.CoreCassonTarget.NoTerminalVertices T) (v : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 1)
    (j : Fin (T.kinkCount 1 v)) (β : Circle) :
    ∃ L : C(Circle, Poincare4D.ThreeStageSmoothAtlas.Incoming.ieSet T v),
      (∀ z : Circle, (((L z : ThreeStageLowSpineComplement T)) : BlockUnion T) =
        Poincare4D.TorusNeighborhood.innerTorPoint T v j (z, β)) ∧ L.Nullhomotopic := by
  obtain ⟨H, h0, h1⟩ :=
    Poincare4D.ActualIncomingNativeCutNextSpec.actualIncomingMarkedCutNullity_holds T hT v j β
  refine ⟨⟨fun z => H (0, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩, h0, H (1, 1), ⟨?_⟩⟩
  exact
    { toContinuousMap := H
      map_zero_left := fun _ => rfl
      map_one_left := h1 }

/-- **Exact raw consumer, native cut.** The literal native statement on the SAME `ieFamily` atlas and the SAME
`ieMarkedChart`, whole annulus source, for the ORIGINAL `T`, `hT`, `v`. -/
theorem exact_raw_native_cut (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
    (hT : Poincare4D.CoreCassonTarget.NoTerminalVertices T) (v : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 1) :
    letI := Poincare4D.ThreeStageSmoothAtlas.lChartedSpace (Poincare4D.ThreeStageSmoothAtlas.Incoming.ieFamily T v)
    letI := Poincare4D.ThreeStageSmoothAtlas.lIsManifold (Poincare4D.ThreeStageSmoothAtlas.Incoming.ieFamily T v)
    ∀ j : Fin (T.kinkCount 1 v),
      ∃ hsrc : Poincare4D.NativeImmersedCap.annulus (Poincare4D.TorusNeighborhood.collarWidth / 2) ⊆
          (Poincare4D.ThreeStageSmoothAtlas.Incoming.ieMarkedChart T v hT j).source,
        ∀ β : Circle,
          (Poincare4D.NativeImmersedCap.cutLoop
            (⊤ : TopologicalSpace.Opens (Poincare4D.ThreeStageSmoothAtlas.Incoming.ieSet T v))
            (Poincare4D.ThreeStageSmoothAtlas.Incoming.ieMarkedChart T v hT j)
            (by norm_num [Poincare4D.TorusNeighborhood.collarWidth])
            hsrc (fun _ _ => Set.mem_univ _) β).Nullhomotopic :=
  Poincare4D.ActualIncomingNativeCutNextSpec.actualIncomingNativeCutNullity_holds T hT v

end Poincare4D.ActualIncomingNativeCutAudit

#print axioms Poincare4D.ActualIncomingNativeCutNextSpec.actualIncomingMarkedCutNullity_holds
#print axioms Poincare4D.ActualIncomingNativeCutNextSpec.actualIncomingNativeCutNullity_holds
#print axioms Poincare4D.ActualIncomingNativeCutAudit.exact_raw_marked_cut
#print axioms Poincare4D.ActualIncomingNativeCutAudit.exact_raw_native_cut
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for (n, c) in #[(`Poincare4D.ActualIncomingNativeCutAudit.exact_raw_marked_cut,
        `Poincare4D.ActualIncomingNativeCutNextSpec.actualIncomingMarkedCutNullity_holds),
      (`Poincare4D.ActualIncomingNativeCutAudit.exact_raw_native_cut,
        `Poincare4D.ActualIncomingNativeCutNextSpec.actualIncomingNativeCutNullity_holds)] do
    let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Invalid exact raw consumer {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
    match ci with
    | .thmInfo v =>
      unless v.value.getUsedConstants.contains c do throwError "Consumer {n} does not consume {c}"
    | _ => throwError "Consumer {n} is not a theorem"
  liftIO <| IO.println "INCOMING_NATIVE_CUT_EXACT_RAW_CONSUMERS_PASS"
