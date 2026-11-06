import TypeIIFirstHeightMargin
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIFirstHeight
  let CE := `Poincare4D.BingShrinking.Whitehead.CantorExit
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `firstHeightMarginTarget, `TypeIIFirstHeightMarginTarget),
    (N ++ `firstHeightRefinementTarget, `TypeIIFirstHeightTarget),
    (N ++ `firstHeightRefinement_holds, `TypeIIFirstHeight),
    (N ++ `Succ, `TypeIIFirstHeightTarget),
    (CE ++ `cantorExitLevels, `WhiteheadCantorExit),
    (CE ++ `exists_ball_avoiding_gaps, `WhiteheadCantorExitDense),
    (`DS045CantorGapIntervals.closedGap, `CantorGapIntervals)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TypeIIFirstHeightMarginTarget, `TypeIIFirstHeightMargin]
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
  for (p, t) in #[(N ++ `firstHeightMargin_holds, N ++ `firstHeightMarginTarget)] do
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
      (N ++ `common_margin, CE ++ `exists_ball_avoiding_gaps),
      (N ++ `firstHeightMargin_holds, N ++ `firstHeightRefinement_holds),
      (N ++ `firstHeightMargin_holds, N ++ `common_margin)] do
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
  let mut stack : Array Name := #[N ++ `firstHeightMargin_holds]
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
  liftIO <| IO.println "TYPE_II_FIRST_HEIGHT_MARGIN_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TYPE_II_FIRST_HEIGHT_MARGIN_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualTypeIIFirstHeightMarginAudit

open Set
open Poincare4D.ActualDepthDesign (stdPath)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement)
open Poincare4D.ActualTypeIIFirstHeight (Succ sourceRead)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre)

/-- **Exact raw + margin consumer, with literal original objects.** For the original `T`, `D`, `w`, gap word `e` and
`ε > 0`, the SAME tuple gives the following:
- a continuous `θ₁`;
- pairwise distinct Cantor exit values `a`, constant on every actual successor trace in either ORIGINAL hatch;
- ONE common margin `δ > 0` such that every level within `δ` of any `a i` avoids every literal middle-third gap
  `closedGap v` with `v.length < e.length + 3`;
- a flat placed disk. -/
theorem exact_raw_first_height_margin (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (e : List Bool) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (θ₁ : ℝ × ℝ → ℝ) (a : Bool × Succ T D w → ℝ) (δ : ℝ),
      Continuous θ₁ ∧ Function.Injective a ∧ (∀ i, a i ∈ cantorExitLevels) ∧
      (∀ (v : Succ T D w) (p : ℝ × ℝ), p ∈ spanHatchHigh 2 →
        sourceRead T D w (gapCentre e) p ∈ toPair '' Set.range (stdPath T (D + 1 + 1) v.val) → θ₁ p = a (true, v)) ∧
      (∀ (v : Succ T D w) (p : ℝ × ℝ), p ∈ spanHatchLow 2 →
        sourceRead T D w (gapCentre e) p ∈ toPair '' Set.range (stdPath T (D + 1 + 1) v.val) → θ₁ p = a (false, v)) ∧
      0 < δ ∧ (∀ (i : Bool × Succ T D w) (y : ℝ), |y - a i| < δ →
        ∀ v : List Bool, v.length < e.length + 3 → y ∉ closedGap v) ∧
      Poincare4D.BingShrinking.IsFlatTwoCell (stagePlacement T D w '' (heightLift θ₁ '' truncDisk 2)) := by
  obtain ⟨-, -, -, W, κ, θ₁, a, -, -, -, -, -, -, hc, hinj, hex, ⟨δ, hδ, hm⟩, -, hpiece, -, -, -, -, -, -, -,
    J, Fdisk, E, -, -, -, -, -, -, -, -, -, -, hflat, -⟩ :=
    Poincare4D.ActualTypeIIFirstHeight.firstHeightMargin_holds T D w e ε hε
  exact ⟨θ₁, a, δ, hc, hinj, hex, fun v p hp h => hpiece (true, v) p ⟨hp, h⟩,
    fun v p hp h => hpiece (false, v) p ⟨hp, h⟩, hδ, hm, hflat⟩

end Poincare4D.ActualTypeIIFirstHeightMarginAudit

#print axioms Poincare4D.ActualTypeIIFirstHeight.firstHeightMargin_holds
#print axioms Poincare4D.ActualTypeIIFirstHeightMarginAudit.exact_raw_first_height_margin
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for (n, p) in #[(`Poincare4D.ActualTypeIIFirstHeightMarginAudit.exact_raw_first_height_margin,
        `Poincare4D.ActualTypeIIFirstHeight.firstHeightMargin_holds)] do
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
  liftIO <| IO.println "TYPE_II_FIRST_HEIGHT_MARGIN_EXACT_RAW_CONSUMER_PASS"
