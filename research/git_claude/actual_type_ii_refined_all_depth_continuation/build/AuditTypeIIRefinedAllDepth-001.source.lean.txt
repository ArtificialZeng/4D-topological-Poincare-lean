import TypeIIRefinedAllDepthLiteral
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIRefinedAllDepth
  let RR := `Poincare4D.ActualTypeIIRefinedRelevel
  let CD := `Poincare4D.ActualTypeIIComponentDescendant
  let RS := `Poincare4D.ActualTypeIIRelevelStep
  let CE := `Poincare4D.BingShrinking.Whitehead.CantorExit
  let W := `Poincare4D.BingShrinking.Whitehead
  let FH := `Poincare4D.ActualTypeIIFirstHeight
  let DT := `Poincare4D.ActualTypeIIDescendantTrace
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `originalRefinedAllDepthContinuationTarget, `TypeIIRefinedAllDepthTarget),
    (N ++ `originalRefinedAllDepthContinuationFullLiteralTarget, `TypeIIRefinedAllDepthFullLiteralTarget),
    (RR ++ `originalRefinedDepthOneRelevelTarget, `TypeIIRefinedDepthOneRelevelTarget),
    (RR ++ `refinedRelevel_holds, `TypeIIRefinedDepthOneRelevelCore),
    (RR ++ `Refined, `TypeIIRefinedDepthOneRelevelTarget),
    (RR ++ `refinedK, `TypeIIRefinedDepthOneRelevelTarget),
    (RR ++ `firstDisk, `TypeIIRefinedDepthOneRelevelTarget),
    (RR ++ `firstDisk_sub, `TypeIIRefinedDepthOneRelevelGeometry),
    (RS ++ `exists_sep, `TypeIIRelevelStep),
    (RS ++ `StageInv, `TypeIIRelevelStepTarget),
    (FH ++ `common_margin, `TypeIIFirstHeightMargin),
    (CE ++ `exists_exitLevels_near, `WhiteheadCantorExitDense),
    (W ++ `exists_relevel_finset, `WhiteheadRotatedRelevel),
    (CD ++ `componentDescendant_holds, `TypeIIComponentDescendantCore),
    (CD ++ `liftVertex, `TypeIIComponentDescendantTarget),
    (`Poincare4D.ActualDepthDesign.ancestor, `DepthTubes),
    (DT ++ `Desc, `TypeIIDescendantTraceTarget),
    (DT ++ `par, `TypeIIDescendantTraceTarget),
    (DT ++ `descPiece, `TypeIIDescendantTraceTarget),
    (DT ++ `isCompact_descPiece, `TypeIIDescendantTrace),
    (DT ++ `disjoint_descPiece, `TypeIIDescendantTrace),
    (DT ++ `desc_nested, `TypeIIDescendantTrace)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TypeIIRefinedAllDepthTarget, `TypeIIRefinedAllDepthFullLiteralTarget,
    `TypeIIRefinedAllDepthGeometry, `TypeIIRefinedAllDepthStep, `TypeIIRefinedAllDepthCore, `TypeIIRefinedAllDepthLiteral]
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
  for (p, t) in #[(N ++ `refinedAllDepth_holds, N ++ `originalRefinedAllDepthContinuationTarget),
      (N ++ `refinedAllDepthFullLiteral_holds, N ++ `originalRefinedAllDepthContinuationFullLiteralTarget)] do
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
      (N ++ `routing, N ++ `children_cast),
      (N ++ `eligible_trace, CD ++ `componentDescendant_holds),
      (N ++ `eligible_trace, N ++ `routing),
      (N ++ `eligible_nest, CD ++ `componentDescendant_holds),
      (N ++ `eligible_nest, N ++ `routing),
      (N ++ `allDepth_geometry, N ++ `eligible_trace),
      (N ++ `allDepth_geometry, N ++ `eligible_nest),
      (N ++ `allDepth_geometry, DT ++ `isCompact_descPiece),
      (N ++ `allDepth_geometry, DT ++ `disjoint_descPiece),
      (N ++ `allDepth_geometry, DT ++ `desc_nested),
      (N ++ `step_exists, N ++ `allDepth_geometry),
      (N ++ `step_exists, CE ++ `exists_exitLevels_near),
      (N ++ `step_exists, W ++ `exists_relevel_finset),
      (N ++ `step_exists, RS ++ `exists_sep),
      (N ++ `step_exists, FH ++ `common_margin),
      (N ++ `stepQ, N ++ `step_exists),
      (N ++ `seqState, N ++ `next),
      (N ++ `refinedAllDepth_holds, RR ++ `refinedRelevel_holds),
      (N ++ `refinedAllDepth_holds, N ++ `routing),
      (N ++ `refinedAllDepth_holds, N ++ `allDepth_geometry),
      (N ++ `refinedAllDepth_holds, N ++ `seqState),
      (N ++ `refinedAllDepth_holds, N ++ `seq_decay),
      (N ++ `refinedAllDepth_holds, N ++ `seq_tele),
      (N ++ `refinedAllDepth_holds, N ++ `seq_outside),
      (N ++ `refinedAllDepthFullLiteral_holds, N ++ `refinedAllDepth_holds)] do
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
  let mut stack : Array Name := #[N ++ `refinedAllDepth_holds, N ++ `refinedAllDepthFullLiteral_holds]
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
  liftIO <| IO.println "TYPE_II_REFINED_ALL_DEPTH_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TYPE_II_REFINED_ALL_DEPTH_ALL_OWNED_STD3_SAFETY_PASS"

namespace Poincare4D.ActualTypeIIRefinedAllDepthAudit

open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- Occurrences of a constant in an expression (audit helper, not an owned declaration). -/
def countConstIn (c : Lean.Name) : Lean.Expr → Nat
  | .const n _ => if n == c then 1 else 0
  | .app f a => countConstIn c f + countConstIn c a
  | .lam _ t b _ => countConstIn c t + countConstIn c b
  | .forallE _ t b _ => countConstIn c t + countConstIn c b
  | .letE _ t v b _ => countConstIn c t + countConstIn c v + countConstIn c b
  | .mdata _ e => countConstIn c e
  | .proj _ _ e => countConstIn c e
  | _ => 0

theorem allDepth_iff_fullLiteral :
    Poincare4D.ActualTypeIIRefinedAllDepth.originalRefinedAllDepthContinuationTarget ↔
      Poincare4D.ActualTypeIIRefinedAllDepth.originalRefinedAllDepthContinuationFullLiteralTarget := Iff.rfl

/-- **Stage zero is literally the accepted refined label type.** -/
theorem stageZero_labels (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) :
    Poincare4D.ActualTypeIIRefinedAllDepth.RefinedAt T D w 0 = Poincare4D.ActualTypeIIRefinedRelevel.Refined T D w :=
  rfl

/-- **Stage zero is literally the accepted refined pieces.** -/
theorem stageZero_pieces (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) :
    (Poincare4D.ActualTypeIIRefinedAllDepth.pieceAt T D w L 0 :
        Poincare4D.ActualTypeIIRefinedRelevel.Refined T D w → Set (ℝ × ℝ)) =
      Poincare4D.ActualTypeIIRefinedRelevel.refinedK L := rfl

end Poincare4D.ActualTypeIIRefinedAllDepthAudit

#print axioms Poincare4D.ActualTypeIIRefinedAllDepth.refinedAllDepth_holds
#print axioms Poincare4D.ActualTypeIIRefinedAllDepth.refinedAllDepthFullLiteral_holds
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIRefinedAllDepth
  let valOf (n : Name) : Option Expr := match env.find? n with
    | some (.thmInfo v) => some v.value
    | some (.defnInfo v) => some v.value
    | _ => none
  let withAux (p : Name) : Array Expr := Id.run do
    let some vb := valOf p | return #[]
    let mut out := #[vb]
    for c in vb.getUsedConstants do
      if p.isPrefixOf c && c != p then
        if let some v := valOf c then out := out.push v
    return out
  -- (1) the accepted predecessor is invoked exactly once
  let tgt := `Poincare4D.ActualTypeIIRefinedRelevel.refinedRelevel_holds
  let total := (withAux (N ++ `refinedAllDepth_holds)).foldl
    (fun s v => s + Poincare4D.ActualTypeIIRefinedAllDepthAudit.countConstIn tgt v) 0
  unless total == 1 do throwError "refinedRelevel_holds is invoked {total} times, expected exactly once"
  -- (2) the ONE selection of each step: a single Classical.choose, in stepQ
  let cnt := Poincare4D.ActualTypeIIRefinedAllDepthAudit.countConstIn
  let some vq := valOf (N ++ `stepQ) | throwError "Missing stepQ"
  unless cnt `Classical.choose vq == 1 do throwError "stepQ does not make exactly one choice"
  -- (3) raw / full-literal and stage-zero identities, all definitional
  for n in [`Poincare4D.ActualTypeIIRefinedAllDepthAudit.allDepth_iff_fullLiteral,
      `Poincare4D.ActualTypeIIRefinedAllDepthAudit.stageZero_labels,
      `Poincare4D.ActualTypeIIRefinedAllDepthAudit.stageZero_pieces] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms ci.name
    unless axs.all allowed.contains do throwError "{n} uses nonstandard axioms: {axs}"
    match ci with
    | .thmInfo v =>
      unless v.value.getUsedConstants.contains `Iff.rfl || v.value.getUsedConstants.contains `rfl ||
          v.value.getUsedConstants.contains `Eq.refl do throwError "{n} is not definitional"
    | _ => throwError "{n} is not a theorem"
  liftIO <| IO.println "TYPE_II_REFINED_ALL_DEPTH_ONE_PREDECESSOR_INVOCATION_PASS"
  liftIO <| IO.println "TYPE_II_REFINED_ALL_DEPTH_ONE_CHOICE_PER_STEP_PASS"
  liftIO <| IO.println "TYPE_II_REFINED_ALL_DEPTH_RAW_FULL_LITERAL_DEFEQ_PASS"
  liftIO <| IO.println "TYPE_II_REFINED_ALL_DEPTH_STAGE_ZERO_IS_ACCEPTED_REFINED_PASS"
  liftIO <| IO.println "TYPE_II_REFINED_ALL_DEPTH_EXACT_LITERAL_CONSUMER_PASS"
