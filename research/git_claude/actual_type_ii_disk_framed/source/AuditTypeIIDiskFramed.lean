import TypeIIDiskFramed
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIDiskFramed
  let F := `Poincare4D.ActualTwistedLongitudeFraming
  let W := `Poincare4D.BingShrinking.Whitehead
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `diskFramedBox, `TypeIIDiskFramedTarget),
    (N ++ `twistedBox, `TypeIIDiskFramedTarget),
    (N ++ `boxModel, `TypeIIDiskFramedTarget),
    (N ++ `typeIIDiskFramedTarget, `TypeIIDiskFramedTarget),
    (N ++ `typeIIBoundaryPointwiseTarget, `TypeIIBoundaryPointwiseTarget),
    (F ++ `relativeFrame, `TwistedFramingTarget),
    (W ++ `tubeChart, `WhiteheadTube),
    (W ++ `collarNormal, `WhiteheadSpanningDiskTubeCollar),
    (W ++ `norm_collarNormal, `WhiteheadSpanningDiskTubeCollar),
    (W ++ `spanClosedTube, `WhiteheadSpanningDiskTubeHatch),
    (W ++ `truncDisk, `WhiteheadSpanningDiskCollarTrunc),
    (W ++ `truncEdge, `WhiteheadSpanningDiskCollarTrunc),
    (W ++ `truncEdge_eq, `WhiteheadSpanningDiskCollarTrunc),
    (W ++ `innerCircleMap, `WhiteheadSpanningDiskCollarRetained),
    (W ++ `range_innerCircleMap, `WhiteheadSpanningDiskCollarRetained),
    (W ++ `spanMap_innerCircleMap, `WhiteheadSpanningDiskCollarRetained),
    (W ++ `boxLift, `WhiteheadSpanningDiskBoxHeight),
    (W ++ `spanBox, `WhiteheadSpanningDiskBoxHeight),
    (W ++ `boxHeight_of_truncEdge, `WhiteheadSpanningDiskBoxHeight),
    (W ++ `boxLift_image_inter_spanBox, `WhiteheadSpanningDiskBoxHeight),
    (W ++ `boxLift_image_truncEdge, `WhiteheadSpanningDiskBoxHeight),
    (W ++ `mem_tubeChart_source_of_norm_le, `WhiteheadSpanningDiskBoxHeight)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TypeIIDiskFramedTarget, `TypeIIBoundaryPointwiseTarget, `TypeIIDiskFramed]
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
  for (p, t) in #[(N ++ `typeIIDiskFramed_holds, N ++ `typeIIDiskFramedTarget),
      (N ++ `typeIIBoundaryPointwise_holds, N ++ `typeIIBoundaryPointwiseTarget)] do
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
      (N ++ `diskFramedBox_injOn, `OpenPartialHomeomorph.injOn),
      (N ++ `diskFramedBox_injOn, W ++ `mem_tubeChart_source_of_norm_le),
      (N ++ `diskFramedBox_surjOn, N ++ `collarNormal_mul_conj),
      (N ++ `continuousOn_diskFramedBox, W ++ `continuous_collarNormal),
      (N ++ `exists_diskFramed_homeomorph, `Continuous.homeoOfEquivCompactToT2),
      (N ++ `exists_diskFramed_homeomorph, N ++ `diskFramedBox_injOn),
      (N ++ `exists_diskFramed_homeomorph, N ++ `diskFramedBox_surjOn),
      (N ++ `exists_diskFramed_homeomorph, N ++ `isCompact_boxModel),
      (N ++ `typeII_inter_box, W ++ `boxLift_image_inter_spanBox),
      (N ++ `typeII_inter_box, W ++ `boxLift_image_truncEdge),
      (N ++ `diskFramed_eq_twisted, N ++ `twisted_fiber),
      (N ++ `typeIIDiskFramed_holds, N ++ `exists_diskFramed_homeomorph),
      (N ++ `typeIIDiskFramed_holds, N ++ `typeII_inter_box),
      (N ++ `typeIIDiskFramed_holds, N ++ `diskFramed_eq_twisted),
      (N ++ `boxLift_innerCircleMap, W ++ `spanMap_innerCircleMap),
      (N ++ `boxLift_innerCircleMap, W ++ `boxHeight_of_truncEdge),
      (N ++ `boxLift_innerCircleMap, W ++ `truncEdge_eq),
      (N ++ `typeIIBoundaryPointwise_holds, N ++ `boxLift_innerCircleMap),
      (N ++ `typeIIBoundaryPointwise_holds, N ++ `diskFramed_eq_twisted)] do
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
  let mut stack : Array Name := #[N ++ `typeIIDiskFramed_holds, N ++ `typeIIBoundaryPointwise_holds]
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
  liftIO <| IO.println "TYPE_II_DISK_FRAMED_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TYPE_II_DISK_FRAMED_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualTypeIIDiskFramedAudit

open Set Metric
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualTypeIIDiskFramed (diskFramedBox twistedBox boxModel)

/-- **Exact raw consumer requested by root (`083baf6cb`): the original boundary parameter, pointwise.** Under the
target hypotheses, for every ORIGINAL source angle `u`, the ORIGINAL type II disk's boundary point
`boxLift W L (innerCircleMap R u)` is the chart point `(u, R, 0)` of the disk-framed box chart. -/
theorem exact_raw_boundary_pointwise {R W w : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) (_hw : 0 < w) (_hwW : w < W)
    (L : ℝ) (u : Real.Angle) :
    boxLift W L (innerCircleMap R u) = diskFramedBox L w (u, ((R : ℝ) : ℂ), 0) :=
  (Poincare4D.ActualTypeIIDiskFramed.typeIIBoundaryPointwise_holds hR hR2 W L w u).1

/-- **Exact raw consumer at the full standard stage radius `R = 2`** (the radius of `Parameters`): the chart is a
homeomorphism of `S¹ × D²(2) × [-1, 1]` onto the ORIGINAL box `spanBox 2 L w`, and the ORIGINAL type II disk meets
that box exactly along `S¹ × {2} × {0}`. -/
theorem exact_raw_full_stage {W w : ℝ} (hw : 0 < w) (hwW : w < W) (L : ℝ) :
    (∃ e : boxModel 2 ≃ₜ spanBox 2 L w, ∀ p : boxModel 2, (e p : Ambient) = diskFramedBox L w p) ∧
    boxLift W L '' truncDisk 2 ∩ spanBox 2 L w =
      diskFramedBox L w '' (univ ×ˢ {((2 : ℝ) : ℂ)} ×ˢ {(0 : ℝ)}) :=
  let h := Poincare4D.ActualTypeIIDiskFramed.typeIIDiskFramed_holds (R := 2) (W := W) (w := w)
    (by norm_num) le_rfl hw hwW L
  ⟨h.1, h.2.1⟩

end Poincare4D.ActualTypeIIDiskFramedAudit

#print axioms Poincare4D.ActualTypeIIDiskFramed.typeIIDiskFramed_holds
#print axioms Poincare4D.ActualTypeIIDiskFramed.typeIIBoundaryPointwise_holds
#print axioms Poincare4D.ActualTypeIIDiskFramedAudit.exact_raw_boundary_pointwise
#print axioms Poincare4D.ActualTypeIIDiskFramedAudit.exact_raw_full_stage
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for (n, p) in #[(`Poincare4D.ActualTypeIIDiskFramedAudit.exact_raw_boundary_pointwise,
        `Poincare4D.ActualTypeIIDiskFramed.typeIIBoundaryPointwise_holds),
      (`Poincare4D.ActualTypeIIDiskFramedAudit.exact_raw_full_stage,
        `Poincare4D.ActualTypeIIDiskFramed.typeIIDiskFramed_holds)] do
    let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Invalid exact raw consumer {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
    match ci with
    | .thmInfo v =>
      unless v.value.getUsedConstants.contains p do throwError "Consumer {n} does not consume {p}"
    | _ => throwError "Consumer {n} is not a theorem"
  liftIO <| IO.println "TYPE_II_DISK_FRAMED_EXACT_RAW_CONSUMERS_PASS"
