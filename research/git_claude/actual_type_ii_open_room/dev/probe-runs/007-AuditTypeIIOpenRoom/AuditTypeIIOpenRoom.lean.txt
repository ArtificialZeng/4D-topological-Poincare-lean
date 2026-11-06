import TypeIIOpenRoom
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIOpenRoom
  let SP := `Poincare4D.ActualTypeIIStagePlacement
  let OCh := `Poincare4D.ActualDesignOpenCharts
  let Dd := `Poincare4D.ActualDesignDatum
  let W := `Poincare4D.BingShrinking.Whitehead
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `stageOpenRoomTarget, `TypeIIOpenRoomTarget),
    (N ++ `placedDiskFlatTarget, `TypeIIOpenRoomTarget),
    (SP ++ `stagePlacement, `TypeIIStagePlacementTarget),
    (SP ++ `mirrorIf, `TypeIIStagePlacementTarget),
    (SP ++ `stagePlacement_of_le, `TypeIIStagePlacement),
    (SP ++ `boxLift_mem_region, `TypeIIStagePlacement),
    (SP ++ `spanBox_subset_region, `TypeIIStagePlacement),
    (OCh ++ `childOpenChart_holds, `DesignOpenCharts),
    (OCh ++ `openStageChart_holds, `DesignOpenCharts),
    (OCh ++ `toPair, `DesignOpenChartsTarget),
    (Dd ++ `childChart, `DesignDatum),
    (Dd ++ `childChart_interior, `DesignDatum),
    (W ++ `levelProd, `WhiteheadStages),
    (W ++ `isFlatTwoCell_boxLift, `WhiteheadSpanningDiskFlat),
    (W ++ `boxLift, `WhiteheadSpanningDiskBoxHeight),
    (W ++ `boxLift_proj, `WhiteheadSpanningDiskBoxHeight),
    (W ++ `spanBox, `WhiteheadSpanningDiskBoxHeight),
    (W ++ `truncDisk, `WhiteheadSpanningDiskCollarTrunc),
    (W ++ `spanDomain, `WhiteheadSpanningDisk),
    (W ++ `norm_spanMap_snd_le, `WhiteheadSpanningDisk),
    (`Poincare4D.BingShrinking.IsFlatTwoCell, `FlatCellStar)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TypeIIOpenRoomTarget, `TypeIIOpenRoom]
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
  for (p, t) in #[(N ++ `stageOpenRoom_holds, N ++ `stageOpenRoomTarget),
      (N ++ `placedDiskFlat_holds, N ++ `placedDiskFlatTarget)] do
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
      (N ++ `exists_room, OCh ++ `childOpenChart_holds),
      (N ++ `exists_room, OCh ++ `openStageChart_holds),
      (N ++ `exists_room, Dd ++ `childChart_interior),
      (N ++ `exists_room, SP ++ `stagePlacement_of_le),
      (N ++ `exists_room, N ++ `mirrorH_toPair),
      (N ++ `exists_room, W ++ `levelProd),
      (N ++ `boxLift_spanDomain_region, W ++ `norm_spanMap_snd_le),
      (N ++ `stageOpenRoom_holds, N ++ `exists_room),
      (N ++ `stageOpenRoom_holds, N ++ `boxLift_spanDomain_region),
      (N ++ `stageOpenRoom_holds, SP ++ `spanBox_subset_region),
      (N ++ `FlatCopy.flat_image_of_openOn, N ++ `FlatCopy.exists_thin_reparam),
      (N ++ `placedDiskFlat_holds, N ++ `exists_room),
      (N ++ `placedDiskFlat_holds, W ++ `isFlatTwoCell_boxLift),
      (N ++ `placedDiskFlat_holds, N ++ `FlatCopy.flat_image_of_openOn),
      (N ++ `placedDiskFlat_holds, SP ++ `boxLift_mem_region),
      (N ++ `placedDiskFlat_holds, `OpenPartialHomeomorph.isOpen_image_of_subset_source)] do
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
  let mut stack : Array Name := #[N ++ `stageOpenRoom_holds, N ++ `placedDiskFlat_holds]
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
  liftIO <| IO.println "TYPE_II_OPEN_ROOM_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TYPE_II_OPEN_ROOM_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualTypeIIOpenRoomAudit

open Set
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement)

/-- **Exact raw consumer: the open room and the flat placed disk, literally.** For the original `T`, `D`, `w`,
there is ONE open partial homeomorphism `E` of `Ambient` whose source contains the whole ORIGINAL capsule lift
`boxLift W L '' spanDomain` (the collar included), with `E` equal to the same-child placement on it. For every
`W > 0`, the placed ORIGINAL type II disk `stagePlacement T D w '' (boxLift W L '' truncDisk 2)` is a flat 2-cell,
and it is the `E`-image of the prototype disk. -/
theorem exact_raw_open_room_flat (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) {W : ℝ} (hW : 0 < W) (L : ℝ) :
    ∃ E : OpenPartialHomeomorph Ambient Ambient,
      boxLift W L '' spanDomain ⊆ E.source ∧
      E '' (boxLift W L '' truncDisk 2) = stagePlacement T D w '' (boxLift W L '' truncDisk 2) ∧
      Poincare4D.BingShrinking.IsFlatTwoCell (stagePlacement T D w '' (boxLift W L '' truncDisk 2)) := by
  obtain ⟨E, hreg, hcap, -, heq, -⟩ := Poincare4D.ActualTypeIIOpenRoom.stageOpenRoom_holds T D w
  refine ⟨E, hcap W L, Set.image_congr fun x hx => heq x ?_,
    Poincare4D.ActualTypeIIOpenRoom.placedDiskFlat_holds T D w hW L⟩
  obtain ⟨p, hp, rfl⟩ := hx
  exact Poincare4D.ActualTypeIIStagePlacement.boxLift_mem_region hp

end Poincare4D.ActualTypeIIOpenRoomAudit

#print axioms Poincare4D.ActualTypeIIOpenRoom.stageOpenRoom_holds
#print axioms Poincare4D.ActualTypeIIOpenRoom.placedDiskFlat_holds
#print axioms Poincare4D.ActualTypeIIOpenRoomAudit.exact_raw_open_room_flat
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for (n, p) in #[(`Poincare4D.ActualTypeIIOpenRoomAudit.exact_raw_open_room_flat,
        `Poincare4D.ActualTypeIIOpenRoom.stageOpenRoom_holds),
      (`Poincare4D.ActualTypeIIOpenRoomAudit.exact_raw_open_room_flat,
        `Poincare4D.ActualTypeIIOpenRoom.placedDiskFlat_holds)] do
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
  liftIO <| IO.println "TYPE_II_OPEN_ROOM_EXACT_RAW_CONSUMER_PASS"
