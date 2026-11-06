import TypeIIDescendantTrace
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIDescendantTrace
  let FH := `Poincare4D.ActualTypeIIFirstHeight
  let PD := `Poincare4D.ActualDepthDesign
  let SP := `Poincare4D.ActualTypeIIStagePlacement
  let W := `Poincare4D.BingShrinking.Whitehead
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `Desc, `TypeIIDescendantTraceTarget),
    (N ++ `par, `TypeIIDescendantTraceTarget),
    (N ++ `descPiece, `TypeIIDescendantTraceTarget),
    (N ++ `descendantTraceTarget, `TypeIIDescendantTraceTarget),
    (FH ++ `Succ, `TypeIIFirstHeightTarget),
    (FH ++ `tubeOf, `TypeIIFirstHeightTarget),
    (FH ++ `hatch, `TypeIIFirstHeightTarget),
    (FH ++ `sourceRead, `TypeIIFirstHeightTarget),
    (FH ++ `successorPiece, `TypeIIFirstHeightTarget),
    (FH ++ `sourceRead_tube, `TypeIIFirstHeight),
    (FH ++ `continuousOn_sourceRead, `TypeIIFirstHeight),
    (SP ++ `stagePlacement_holds, `TypeIIStagePlacement),
    (PD ++ `ancestor, `DepthTubes),
    (PD ++ `relStd, `DepthTubes),
    (PD ++ `stdPath_ancestor, `DepthTubes),
    (PD ++ `relStd_succ_interior, `DepthTubes),
    (PD ++ `stdPattern_interior, `DepthTubes),
    (PD ++ `stdPath_succ_interior, `DepthTubes),
    (PD ++ `isOpen_image_openTorus, `DepthTubes),
    (PD ++ `disjoint_stdPath, `DepthTubes),
    (PD ++ `stdPath, `DepthDesignContract),
    (W ++ `truncDisk_inter_preimage, `WhiteheadSpanningDiskCollarTrunc),
    (W ++ `spanMap_hatchLow_apply, `WhiteheadSpanningDiskTubeHatch),
    (W ++ `spanMap_hatchHigh_apply, `WhiteheadSpanningDiskTubeHatch),
    (W ++ `spanMap_innerCircleMap, `WhiteheadSpanningDiskCollarRetained)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TypeIIDescendantTraceTarget, `TypeIIDescendantTrace]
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
  for (p, t) in #[(N ++ `descendantTrace_holds, N ++ `descendantTraceTarget)] do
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
      (N ++ `desc_strict, PD ++ `stdPath_ancestor),
      (N ++ `desc_strict, PD ++ `relStd_succ_interior),
      (N ++ `lowRead_strict, FH ++ `sourceRead_tube),
      (N ++ `lowRead_strict, W ++ `spanMap_hatchLow_apply),
      (N ++ `highRead_strict, W ++ `spanMap_hatchHigh_apply),
      (N ++ `desc_trace_iff, SP ++ `stagePlacement_holds),
      (N ++ `desc_trace_iff, W ++ `truncDisk_inter_preimage),
      (N ++ `desc_trace_iff, W ++ `spanMap_innerCircleMap),
      (N ++ `desc_trace_iff, N ++ `desc_read_strict),
      (N ++ `disjoint_descPiece, PD ++ `disjoint_stdPath),
      (N ++ `isCompact_descPiece, FH ++ `continuousOn_sourceRead),
      (N ++ `isOpen_toPair_image, PD ++ `isOpen_image_openTorus),
      (N ++ `stdPath_deep_interior, PD ++ `stdPath_succ_interior),
      (N ++ `desc_nested, N ++ `isOpen_toPair_image),
      (N ++ `desc_nested, PD ++ `stdPattern_interior),
      (N ++ `desc_nested, FH ++ `continuousOn_sourceRead),
      (N ++ `desc_nested, N ++ `descPiece_subset_interior),
      (N ++ `descendantTrace_holds, N ++ `desc_nested),
      (N ++ `descendantTrace_holds, N ++ `desc_trace_iff),
      (N ++ `descendantTrace_holds, N ++ `disjoint_descPiece),
      (N ++ `descendantTrace_holds, N ++ `isCompact_descPiece),
      (N ++ `descendantTrace_holds, N ++ `eqDesc0)] do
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
  let mut stack : Array Name := #[N ++ `descendantTrace_holds]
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
  liftIO <| IO.println "TYPE_II_DESCENDANT_TRACE_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TYPE_II_DESCENDANT_TRACE_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualTypeIIDescendantTraceAudit

open Set
open Poincare4D.ActualDepthDesign (stdPath ancestor)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair)
open Poincare4D.ActualTypeIIFirstHeight (sourceRead)

/-- **Exact raw consumer, with literal original objects.** For the original `T`, `D`, `w`, level `L`, and every
finite depth `j`, write every descendant tube through the ORIGINAL `ancestor` and the literal ORIGINAL hatches. Then:
- each source trace on the truncated disk lies in one of the two hatches;
- the source trace of a depth-`(j + 2)` descendant in a hatch lies in the source interior of the trace of its literal
  `T.children` parent in the SAME hatch. -/
theorem exact_raw_descendant_trace (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (j : ℕ) :
    (∀ (v : Vertex T (D + 1 + (j + 1))), ancestor T (D + 1) (j + 1) v = w →
      ∀ p ∈ truncDisk 2, sourceRead T D w L p ∈ toPair '' Set.range (stdPath T (D + 1 + (j + 1)) v) →
        p ∈ spanHatchHigh 2 ∨ p ∈ spanHatchLow 2) ∧
    (∀ (v : Vertex T (D + 1 + (j + 1 + 1))), ancestor T (D + 1) (j + 1 + 1) v = w →
      (spanHatchLow 2 ∩ sourceRead T D w L ⁻¹' (toPair '' Set.range (stdPath T (D + 1 + (j + 1 + 1)) v)) ⊆
        interior (spanHatchLow 2 ∩ sourceRead T D w L ⁻¹'
          (toPair '' Set.range (stdPath T (D + 1 + (j + 1)) (T.children (D + 1 + (j + 1)) v).1)))) ∧
      (spanHatchHigh 2 ∩ sourceRead T D w L ⁻¹' (toPair '' Set.range (stdPath T (D + 1 + (j + 1 + 1)) v)) ⊆
        interior (spanHatchHigh 2 ∩ sourceRead T D w L ⁻¹'
          (toPair '' Set.range (stdPath T (D + 1 + (j + 1)) (T.children (D + 1 + (j + 1)) v).1))))) := by
  obtain ⟨-, -, htr, hnest, -⟩ := Poincare4D.ActualTypeIIDescendantTrace.descendantTrace_holds T D w L
  refine ⟨fun v hv p hp h => ?_, fun v hv => ⟨hnest j false ⟨v, hv⟩, hnest j true ⟨v, hv⟩⟩⟩
  obtain ⟨b, hb⟩ := (htr j ⟨v, hv⟩ p hp).1 h
  cases b
  · exact Or.inr hb.1
  · exact Or.inl hb.1

end Poincare4D.ActualTypeIIDescendantTraceAudit

#print axioms Poincare4D.ActualTypeIIDescendantTrace.descendantTrace_holds
#print axioms Poincare4D.ActualTypeIIDescendantTraceAudit.exact_raw_descendant_trace
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for (n, p) in #[(`Poincare4D.ActualTypeIIDescendantTraceAudit.exact_raw_descendant_trace,
        `Poincare4D.ActualTypeIIDescendantTrace.descendantTrace_holds)] do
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
  liftIO <| IO.println "TYPE_II_DESCENDANT_TRACE_EXACT_RAW_CONSUMER_PASS"
