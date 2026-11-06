import TypeIIStagePlacement
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIStagePlacement
  let OC := `Poincare4D.ActualTypeIIOriginalChild
  let N2 := `Poincare4D.ActualTypeIIDiskFramed
  let Dd := `Poincare4D.ActualDesignDatum
  let P := `Poincare4D.ActualDepthDesign
  let W := `Poincare4D.BingShrinking.Whitehead
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `mirrorIf, `TypeIIStagePlacementTarget),
    (N ++ `stagePlacement, `TypeIIStagePlacementTarget),
    (N ++ `stageBox, `TypeIIStagePlacementTarget),
    (N ++ `two, `TypeIIStagePlacementTarget),
    (N ++ `stagePlacementTarget, `TypeIIStagePlacementTarget),
    (OC ++ `diskTwist, `TypeIIOriginalChildTarget),
    (OC ++ `diskParam, `TypeIIOriginalChildTarget),
    (OC ++ `old_comp_transition, `TypeIIOriginalChild),
    (OC ++ `diskTwistHomeo, `TypeIIOriginalChild),
    (OC ++ `gaugeHomeo, `TypeIIOriginalChild),
    (N2 ++ `diskFramedBox, `TypeIIDiskFramedTarget),
    (N2 ++ `diskFramedBox_surjOn, `TypeIIDiskFramed),
    (N2 ++ `diskFramedBox_mem, `TypeIIDiskFramed),
    (N2 ++ `typeII_inter_box, `TypeIIDiskFramed),
    (N2 ++ `typeIIBoundaryPointwise_holds, `TypeIIDiskFramed),
    (`Poincare4D.ActualDesignLevelTube.mirrorP, `DesignLevelTubeTarget),
    (`Poincare4D.ActualDesignOpenCharts.toPair, `DesignOpenChartsTarget),
    (Dd ++ `childChart, `DesignDatum),
    (Dd ++ `injective_childChart, `DesignDatum),
    (P ++ `stdPath, `DepthDesignContract),
    (P ++ `injective_stdPath, `DepthDesignContract),
    (W ++ `tubeChart, `WhiteheadTube),
    (W ++ `boxLift, `WhiteheadSpanningDiskBoxHeight),
    (W ++ `boxLift_proj, `WhiteheadSpanningDiskBoxHeight),
    (W ++ `spanBox, `WhiteheadSpanningDiskBoxHeight),
    (W ++ `truncDisk, `WhiteheadSpanningDiskCollarTrunc),
    (W ++ `innerCircleMap, `WhiteheadSpanningDiskCollarRetained),
    (W ++ `norm_spanMap_snd_le, `WhiteheadSpanningDisk),
    (W ++ `norm_tubeChart_le, `WhiteheadSpanningDiskSlice)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TypeIIStagePlacementTarget, `TypeIIStagePlacement]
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
  for (p, t) in #[(N ++ `stagePlacement_holds, N ++ `stagePlacementTarget)] do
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
      (N ++ `injective_place, P ++ `injective_stdPath),
      (N ++ `injective_place, Dd ++ `injective_childChart),
      (N ++ `injOn_stagePlacement, N ++ `injective_place),
      (N ++ `stagePlacement_diskFramedBox, OC ++ `old_comp_transition),
      (N ++ `stagePlacement_diskFramedBox, N ++ `place_diskTube),
      (N ++ `boxLift_mem_region, W ++ `boxLift_proj),
      (N ++ `boxLift_mem_region, W ++ `norm_spanMap_snd_le),
      (N ++ `spanBox_subset_region, W ++ `norm_tubeChart_le),
      (N ++ `stagePlacement_holds, OC ++ `diskTwistHomeo),
      (N ++ `stagePlacement_holds, OC ++ `gaugeHomeo),
      (N ++ `stagePlacement_holds, N2 ++ `typeIIBoundaryPointwise_holds),
      (N ++ `stagePlacement_holds, N2 ++ `diskFramedBox_surjOn),
      (N ++ `stagePlacement_holds, N2 ++ `diskFramedBox_mem),
      (N ++ `stagePlacement_holds, N2 ++ `typeII_inter_box),
      (N ++ `stagePlacement_holds, `Set.InjOn.image_inter),
      (N ++ `stagePlacement_holds, N ++ `injOn_stagePlacement)] do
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
  let mut stack : Array Name := #[N ++ `stagePlacement_holds]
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
  liftIO <| IO.println "TYPE_II_STAGE_PLACEMENT_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TYPE_II_STAGE_PLACEMENT_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualTypeIIStagePlacementAudit

open Set
open Poincare4D.ActualDepthDesign (stdPath)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement)

/-- **Exact raw consumer: the placed type II disk on the ORIGINAL stage box, written with literal original
objects.** For the original `T`, `D`, `w`, a full-stage gap `[L - w₀, L + w₀]` and `w₀ < W`, the placed ORIGINAL
box-avoiding disk meets the literal box `{x | (x.1, x.2.2) ∈ toPair '' range (stdPath T (D + 1) w) ∧ x.2.1 ∈
Icc (L - w₀) (L + w₀)}` exactly in the placed images of the ORIGINAL boundary points `boxLift W L (innerCircleMap 2 u)`,
all at height `L`. -/
theorem exact_raw_placed_disk_meets_stage_box (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) {W w₀ : ℝ}
    (hw : 0 < w₀) (hwW : w₀ < W) (L : ℝ) :
    stagePlacement T D w '' (boxLift W L '' truncDisk 2) ∩
        {x : Ambient | (x.1, x.2.2) ∈ toPair '' Set.range (stdPath T (D + 1) w) ∧ x.2.1 ∈ Icc (L - w₀) (L + w₀)} =
      range (fun u : Real.Angle => stagePlacement T D w (boxLift W L (innerCircleMap 2 u))) ∧
    ∀ u : Real.Angle, (stagePlacement T D w (boxLift W L (innerCircleMap 2 u))).2.1 = L := by
  obtain ⟨J, Fdisk, -, -, -, -, -, hcirc, hint⟩ :=
    Poincare4D.ActualTypeIIStagePlacement.stagePlacement_holds T D w hw hwW L
  refine ⟨?_, fun u => by rw [hcirc u]⟩
  have e : (fun u : Real.Angle => stagePlacement T D w (boxLift W L (innerCircleMap 2 u))) =
      fun u => (((Fdisk (u, Poincare4D.ActualTypeIIStagePlacement.two)).1, L,
        ((Fdisk (u, Poincare4D.ActualTypeIIStagePlacement.two)).2 : ℂ)) : Ambient) := funext hcirc
  rw [e]
  exact hint

end Poincare4D.ActualTypeIIStagePlacementAudit

#print axioms Poincare4D.ActualTypeIIStagePlacement.stagePlacement_holds
#print axioms Poincare4D.ActualTypeIIStagePlacementAudit.exact_raw_placed_disk_meets_stage_box
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for (n, p) in #[(`Poincare4D.ActualTypeIIStagePlacementAudit.exact_raw_placed_disk_meets_stage_box,
        `Poincare4D.ActualTypeIIStagePlacement.stagePlacement_holds)] do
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
  liftIO <| IO.println "TYPE_II_STAGE_PLACEMENT_EXACT_RAW_CONSUMER_PASS"
