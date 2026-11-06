import TypeIIFirstHeight
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIFirstHeight
  let OR := `Poincare4D.ActualTypeIIOpenRoom
  let CE := `Poincare4D.BingShrinking.Whitehead.CantorExit
  let OC := `Poincare4D.ActualTypeIIOriginalChild
  let PD := `Poincare4D.ActualDepthDesign
  let SP := `Poincare4D.ActualTypeIIStagePlacement
  let Dd := `Poincare4D.ActualDesignDatum
  let W := `Poincare4D.BingShrinking.Whitehead
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `Succ, `TypeIIFirstHeightTarget),
    (N ++ `tubeOf, `TypeIIFirstHeightTarget),
    (N ++ `hatch, `TypeIIFirstHeightTarget),
    (N ++ `sourceRead, `TypeIIFirstHeightTarget),
    (N ++ `successorPiece, `TypeIIFirstHeightTarget),
    (N ++ `firstHeightRefinementTarget, `TypeIIFirstHeightTarget),
    (SP ++ `stagePlacement, `TypeIIStagePlacementTarget),
    (SP ++ `stageBox, `TypeIIStagePlacementTarget),
    (SP ++ `stagePlacement_holds, `TypeIIStagePlacement),
    (SP ++ `stagePlacement_diskFramedBox, `TypeIIStagePlacement),
    (SP ++ `spanBox_subset_region, `TypeIIStagePlacement),
    (OR ++ `stageOpenRoom_holds, `TypeIIOpenRoom),
    (OC ++ `norm_gauge_diskTwist, `TypeIIOriginalChild),
    (PD ++ `stdPath, `DepthDesignContract),
    (PD ++ `stdPath_succ, `DepthDesignContract),
    (PD ++ `disjoint_stdPath, `DepthTubes),
    (Dd ++ `stdPattern_eq_chart, `DesignDatum),
    (Dd ++ `childChart_interior, `DesignDatum),
    (CE ++ `cantorExitLevels, `WhiteheadCantorExit),
    (CE ++ `gapCentre, `WhiteheadCantorExit),
    (CE ++ `gapHalfWidth, `WhiteheadCantorExit),
    (CE ++ `exists_symmetric_cantor_exits, `WhiteheadCantorExit),
    (CE ++ `gapCentre_mem_closedGap, `WhiteheadCantorExit),
    (CE ++ `exists_exitLevels_near, `WhiteheadCantorExitDense),
    (`DS045CantorGapIntervals.closedGap, `CantorGapIntervals),
    (W ++ `exists_relevel_finset, `WhiteheadRotatedRelevel),
    (W ++ `spanHatchLow, `WhiteheadSpanningDiskTubeHatch),
    (W ++ `spanHatchHigh, `WhiteheadSpanningDiskTubeHatch),
    (W ++ `spanMap_hatchLow_apply, `WhiteheadSpanningDiskTubeHatch),
    (W ++ `spanMap_hatchHigh_apply, `WhiteheadSpanningDiskTubeHatch),
    (W ++ `truncDisk_inter_preimage, `WhiteheadSpanningDiskCollarTrunc),
    (W ++ `spanMap_innerCircleMap, `WhiteheadSpanningDiskCollarRetained),
    (W ++ `heightLift, `WhiteheadSpanningDiskHeight),
    (W ++ `boxHeight, `WhiteheadSpanningDiskBoxHeight),
    (W ++ `boxHeight_clasp_lt, `WhiteheadSpanningDiskBoxHeight),
    (W ++ `isFlatTwoCell_heightLift_truncDisk, `WhiteheadSpanningDiskFlat),
    (W ++ `IsFlatTwoCell.image_of_openOn, `WhiteheadPlacedFlat)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TypeIIFirstHeightTarget, `TypeIIFirstHeight]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[idx.toNat]!
      if owned.contains modName then
        if ci.isAxiom then throwError "Owned axiom: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        counts := counts.insert modName (counts.getD modName 0 + 1)
        count := count + 1
  -- exact frozen target types
  for (p, t) in #[(N ++ `firstHeightRefinement_holds, N ++ `firstHeightRefinementTarget)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "{p} does not have the frozen target type {t}"
  -- direct consumption, following generated auxiliary proofs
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
  for (p, c) in #[
      (N ++ `sourceRead_tube, SP ++ `stagePlacement_diskFramedBox),
      (N ++ `sourceRead_tube, OC ++ `norm_gauge_diskTwist),
      (N ++ `succ_strict, PD ++ `stdPath_succ),
      (N ++ `succ_strict, Dd ++ `stdPattern_eq_chart),
      (N ++ `succ_strict, Dd ++ `childChart_interior),
      (N ++ `lowRead_strict, W ++ `spanMap_hatchLow_apply),
      (N ++ `highRead_strict, W ++ `spanMap_hatchHigh_apply),
      (N ++ `successorPiece_subset_interior, N ++ `isOpenMap_lowMap),
      (N ++ `successorPiece_subset_interior, N ++ `isOpenMap_highMap),
      (N ++ `trace_iff, SP ++ `stagePlacement_holds),
      (N ++ `trace_iff, W ++ `truncDisk_inter_preimage),
      (N ++ `trace_iff, W ++ `spanMap_innerCircleMap),
      (N ++ `trace_iff, N ++ `sourceRead_tube),
      (N ++ `trace_iff, N ++ `succ_read_strict),
      (N ++ `continuousOn_sourceRead, OR ++ `stageOpenRoom_holds),
      (N ++ `disjoint_successorPiece, PD ++ `disjoint_stdPath),
      (N ++ `firstHeightRefinement_holds, CE ++ `exists_symmetric_cantor_exits),
      (N ++ `firstHeightRefinement_holds, CE ++ `exists_exitLevels_near),
      (N ++ `firstHeightRefinement_holds, W ++ `exists_relevel_finset),
      (N ++ `firstHeightRefinement_holds, W ++ `isFlatTwoCell_heightLift_truncDisk),
      (N ++ `firstHeightRefinement_holds, W ++ `IsFlatTwoCell.image_of_openOn),
      (N ++ `firstHeightRefinement_holds, W ++ `boxHeight_clasp_lt),
      (N ++ `firstHeightRefinement_holds, N ++ `trace_iff),
      (N ++ `firstHeightRefinement_holds, N ++ `isCompact_successorPiece),
      (N ++ `firstHeightRefinement_holds, N ++ `disjoint_successorPiece),
      (N ++ `firstHeightRefinement_holds, OR ++ `stageOpenRoom_holds),
      (N ++ `firstHeightRefinement_holds, SP ++ `stagePlacement_holds)] do
    unless (← usedBy p).contains c do throwError "{p} does not consume {c}"
  -- direct supplier frontier of the owned proofs: no shrinking, reembedding, nullity or standardness module
  let modOf (n : Name) : Name := match env.getModuleIdxFor? n with
    | some idx => env.header.moduleNames[idx.toNat]!
    | none => `none
  let library := #["Mathlib", "Init", "Lean", "Std", "Batteries", "Aesop", "Qq", "Plausible", "ImportGraph",
    "LeanSearchClient", "ProofWidgets"]
  let bad := #["Shrink", "Bing", "Reembed", "Mitosis", "Nullity", "Standardness"]
  let isBad (m : Name) : Bool := bad.any (fun b => (m.toString.splitOn b).length > 1)
  let isLib (m : Name) : Bool := library.any (fun l => m.toString.startsWith l)
  let mut frontier : Std.HashSet Name := {}
  for (n, ci) in env.constants.toList do
    if owned.contains (modOf n) then
      let used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
      for c in used do
        let m := modOf c
        unless owned.contains m || isLib m do
          if isBad m then throwError "Owned proof directly consumes {c} from excluded module {m}"
          frontier := frontier.insert m
  for m in frontier.toList do
    liftIO <| IO.println s!"DIRECT_SUPPLIER_MODULE\t{m}"
  -- full transitive closure, reported
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[N ++ `firstHeightRefinement_holds]
  let mut mods : Std.HashSet Name := {}
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    mods := mods.insert (modOf n)
    if let some ci := env.find? n then
      for c in ci.type.getUsedConstants do
        unless seen.contains c do stack := stack.push c
      if let some val := ci.value? (allowOpaque := true) then
        for c in val.getUsedConstants do
          unless seen.contains c do stack := stack.push c
  let mut projectMods := 0
  for m in mods.toList do
    unless isLib m do
      projectMods := projectMods + 1
      if isBad m then liftIO <| IO.println s!"CLOSURE_SUPPLIER_INTERNAL_MODULE\t{m}"
  liftIO <| IO.println s!"CLOSURE_PROJECT_MODULES\t{projectMods}"
  liftIO <| IO.println s!"TRANSITIVE_CLOSURE\t{seen.size}"
  for modName in owned do
    let k := counts.getD modName 0
    if k == 0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "TYPE_II_FIRST_HEIGHT_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TYPE_II_FIRST_HEIGHT_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualTypeIIFirstHeightAudit

open Set
open Poincare4D.ActualDepthDesign (stdPath)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement)
open Poincare4D.ActualTypeIIFirstHeight (Succ sourceRead)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre)

/-- **Exact raw consumer, with literal original objects.** For the original `T`, `D`, `w`, gap word `e` and
`ε > 0`, there are a continuous height `θ₁` and pairwise distinct Cantor exit values `a`, constant on every actual
successor trace in either ORIGINAL hatch (`spanHatchHigh 2` / `spanHatchLow 2` read through the SAME placement into
the literal tube `toPair '' range (stdPath T (D + 2) v)`). Every successor trace on the truncated disk lies in a
hatch. The placed disk is a flat 2-cell and meets the literal ORIGINAL stage box exactly in a circle at the gap
centre. -/
theorem exact_raw_first_height (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (e : List Bool) {ε : ℝ}
    (hε : 0 < ε) :
    (∀ (v : Succ T D w) (p : ℝ × ℝ), p ∈ truncDisk 2 →
      sourceRead T D w (gapCentre e) p ∈ toPair '' Set.range (stdPath T (D + 1 + 1) v.val) →
        p ∈ spanHatchHigh 2 ∨ p ∈ spanHatchLow 2) ∧
    ∃ (θ₁ : ℝ × ℝ → ℝ) (a : Bool × Succ T D w → ℝ),
      Continuous θ₁ ∧ Function.Injective a ∧ (∀ i, a i ∈ cantorExitLevels) ∧
      (∀ (v : Succ T D w) (p : ℝ × ℝ), p ∈ spanHatchHigh 2 →
        sourceRead T D w (gapCentre e) p ∈ toPair '' Set.range (stdPath T (D + 1 + 1) v.val) → θ₁ p = a (true, v)) ∧
      (∀ (v : Succ T D w) (p : ℝ × ℝ), p ∈ spanHatchLow 2 →
        sourceRead T D w (gapCentre e) p ∈ toPair '' Set.range (stdPath T (D + 1 + 1) v.val) → θ₁ p = a (false, v)) ∧
      Poincare4D.BingShrinking.IsFlatTwoCell (stagePlacement T D w '' (heightLift θ₁ '' truncDisk 2)) ∧
      ∃ γ : Real.Angle → Ambient, (∀ u, (γ u).2.1 = gapCentre e) ∧
        stagePlacement T D w '' (heightLift θ₁ '' truncDisk 2) ∩
          {x : Ambient | (x.1, x.2.2) ∈ toPair '' Set.range (stdPath T (D + 1) w) ∧ x.2.1 ∈ closedGap e} =
          range γ := by
  obtain ⟨-, -, htr, W, κ, θ₁, a, -, -, -, -, -, -, hc, hinj, hex, -, hpiece, -, -, -, -, -, hstage, -,
    J, Fdisk, E, -, -, -, -, -, -, -, -, -, -, hflat, hint⟩ :=
    Poincare4D.ActualTypeIIFirstHeight.firstHeightRefinement_holds T D w e ε hε
  refine ⟨fun v p hp h => ?_, θ₁, a, hc, hinj, hex, fun v p hp h => hpiece (true, v) p ⟨hp, h⟩,
    fun v p hp h => hpiece (false, v) p ⟨hp, h⟩, hflat,
    fun u => (((Fdisk (u, Poincare4D.ActualTypeIIStagePlacement.two)).1, gapCentre e,
      ((Fdisk (u, Poincare4D.ActualTypeIIStagePlacement.two)).2 : ℂ)) : Ambient), fun _ => rfl, ?_⟩
  · obtain ⟨b, hb⟩ := (htr v p hp).1 h
    cases b
    · exact Or.inr hb.1
    · exact Or.inl hb.1
  · have hs : {x : Ambient | (x.1, x.2.2) ∈ toPair '' Set.range (stdPath T (D + 1) w) ∧ x.2.1 ∈ closedGap e} =
        Poincare4D.ActualTypeIIStagePlacement.stageBox T D w (gapCentre e)
          (Poincare4D.BingShrinking.Whitehead.CantorExit.gapHalfWidth e) := hstage.symm
    rw [hs]
    exact hint

end Poincare4D.ActualTypeIIFirstHeightAudit

#print axioms Poincare4D.ActualTypeIIFirstHeight.firstHeightRefinement_holds
#print axioms Poincare4D.ActualTypeIIFirstHeightAudit.exact_raw_first_height
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for (n, p) in #[(`Poincare4D.ActualTypeIIFirstHeightAudit.exact_raw_first_height,
        `Poincare4D.ActualTypeIIFirstHeight.firstHeightRefinement_holds)] do
    let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Invalid exact raw consumer {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
    match ci with
    | .thmInfo v =>
      let used := v.value.getUsedConstants
      let aux := used.filter (fun c => n.isPrefixOf c)
      let mut all := used
      for a in aux do
        if let some (.thmInfo av) := env.find? a then all := all ++ av.value.getUsedConstants
      unless all.contains p do throwError "Consumer {n} does not consume {p}"
    | _ => throwError "Consumer {n} is not a theorem"
  liftIO <| IO.println "TYPE_II_FIRST_HEIGHT_EXACT_RAW_CONSUMER_PASS"
