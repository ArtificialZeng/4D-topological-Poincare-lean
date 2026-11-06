import TypeIIRamifiedHatchLiteral
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIRamifiedHatch
  let HM := `Poincare4D.ActualTypeIIHatchMeridian
  let AF := `Poincare4D.CassonDesignRealization.ArbitraryFinite
  let W := `Poincare4D.BingShrinking.Whitehead
  let FH := `Poincare4D.ActualTypeIIFirstHeight
  let DT := `Poincare4D.ActualTypeIIDescendantTrace
  let OC := `Poincare4D.ActualDesignOpenCharts
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `originalRamifiedPhaseTarget, `TypeIIRamifiedHatchTarget),
    (N ++ `originalRamifiedHatchComponentTarget, `TypeIIRamifiedHatchTarget),
    (N ++ `originalRamifiedChildParameterTarget, `TypeIIRamifiedHatchTarget),
    (N ++ `originalRamifiedPhaseFullLiteralTarget, `TypeIIRamifiedHatchFullLiteralTarget),
    (N ++ `originalRamifiedHatchComponentFullLiteralTarget, `TypeIIRamifiedHatchFullLiteralTarget),
    (N ++ `originalRamifiedChildParameterFullLiteralTarget, `TypeIIRamifiedHatchFullLiteralTarget),
    (AF ++ `phaseExponent, `Poincare4D.Freedman.Casson.FiniteCancellation.HostNormalPhase),
    (AF ++ `innerPhaseExtension, `Poincare4D.Freedman.Casson.FiniteCancellation.HostNormalPhase),
    (OC ++ `childPhase, `DesignOpenCharts),
    (OC ++ `childC_ne, `DesignOpenCharts),
    (OC ++ `angleH_apply, `DesignOpenCharts),
    (HM ++ `conjIf, `TypeIIHatchMeridianTarget),
    (HM ++ `hatchMap, `TypeIIHatchMeridianTarget),
    (HM ++ `hatchParam, `TypeIIHatchMeridianTarget),
    (HM ++ `diskUinv, `TypeIIHatchMeridianTarget),
    (HM ++ `phase_unclamped, `TypeIIHatchMeridian),
    (HM ++ `childA_eq, `TypeIIHatchMeridian),
    (HM ++ `childC_eq, `TypeIIHatchMeridian),
    (HM ++ `successor_holds, `TypeIIHatchMeridian),
    (HM ++ `inverse_holds, `TypeIIHatchMeridian),
    (HM ++ `hatchMap_injective, `TypeIIHatchMeridian),
    (HM ++ `guard_iff, `TypeIIHatchComponent),
    (HM ++ `angle_θ₀, `TypeIIHatchComponent),
    (HM ++ `norm_diskUinv, `TypeIIHatchComponent),
    (DT ++ `descPiece, `TypeIIDescendantTraceTarget),
    (FH ++ `toPair_injective, `TypeIIFirstHeight),
    (W ++ `slice_generic, `WhiteheadSpanningDiskSlice),
    (W ++ `norm_tubeChart_le_seventeen_sixtyfourths, `WhiteheadRotationPair),
    (W ++ `tubeChart_arcI, `WhiteheadSpanningDiskTube),
    (W ++ `tubeChart_arcIII, `WhiteheadSpanningDiskTube),
    (W ++ `WI_of_ge, `WhiteheadTube),
    (W ++ `arcMap, `WhiteheadTube),
    (W ++ `AI, `WhiteheadTube),
    (W ++ `AIII, `WhiteheadTube),
    (W ++ `tubeChart, `WhiteheadTube),
    (W ++ `frameInv, `TubeCharts),
    (W ++ `frameMap_frameInv, `TubeCharts),
    (W ++ `norm_frameMap, `TubeCharts),
    (W ++ `lq, `LevelLoop),
    (W ++ `norm_lq, `LevelLoop)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TypeIIRamifiedHatchTarget, `TypeIIRamifiedHatchFullLiteralTarget,
    `TypeIIRamifiedPhase, `TypeIIRamifiedComponents, `TypeIIRamifiedChild, `TypeIIRamifiedHatchLiteral]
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
  for (p, t) in #[(N ++ `ramifiedPhase_holds, N ++ `originalRamifiedPhaseTarget),
      (N ++ `ramifiedComponent_holds, N ++ `originalRamifiedHatchComponentTarget),
      (N ++ `ramifiedChild_holds, N ++ `originalRamifiedChildParameterTarget),
      (N ++ `ramifiedPhaseFullLiteral_holds, N ++ `originalRamifiedPhaseFullLiteralTarget),
      (N ++ `ramifiedHatchComponentFullLiteral_holds, N ++ `originalRamifiedHatchComponentFullLiteralTarget),
      (N ++ `ramifiedChildParameterFullLiteral_holds, N ++ `originalRamifiedChildParameterFullLiteralTarget)] do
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
      (N ++ `phase_product, HM ++ `phase_unclamped),
      (N ++ `phase_product, N ++ `unit_eq),
      (N ++ `phase_product, N ++ `even_zpow),
      (N ++ `angleH_phaseLift, N ++ `phase_product),
      (N ++ `angleH_phaseLift, N ++ `exp_arctan_ratio),
      (N ++ `term_le, N ++ `abs_arctan_le),
      (N ++ `phaseLift_le, N ++ `term_le),
      (N ++ `budget_small, N ++ `budget_term_le),
      (N ++ `ramifiedPhase_holds, N ++ `factor_bounds),
      (N ++ `ramifiedPhase_holds, N ++ `phase_product),
      (N ++ `ramifiedPhase_holds, N ++ `continuousOn_phaseLift),
      (N ++ `ramifiedPhase_holds, N ++ `angleH_phaseLift),
      (N ++ `ramifiedPhase_holds, N ++ `phaseLift_le),
      (N ++ `ramifiedPhase_holds, N ++ `budget_small),
      (N ++ `arc_at, W ++ `tubeChart_arcI),
      (N ++ `arc_at, W ++ `tubeChart_arcIII),
      (N ++ `arc_at, W ++ `WI_of_ge),
      (N ++ `guard_angle', HM ++ `angle_θ₀),
      (N ++ `point_generic, N ++ `arc_at),
      (N ++ `point_generic, N ++ `alpha_range),
      (N ++ `point_generic, N ++ `guard_angle'),
      (N ++ `point_generic, N ++ `back_of_W),
      (N ++ `point_generic, N ++ `norm_W),
      (N ++ `components_generic, W ++ `slice_generic),
      (N ++ `components_generic, W ++ `norm_tubeChart_le_seventeen_sixtyfourths),
      (N ++ `components_generic, N ++ `arc_at),
      (N ++ `components_generic, N ++ `point_generic),
      (N ++ `components_generic, N ++ `source_of_W),
      (N ++ `components_generic, HM ++ `hatchMap_injective),
      (N ++ `budget_lt_one, N ++ `budget_small),
      (N ++ `ramifiedComponent_holds, N ++ `components_generic),
      (N ++ `ramifiedComponent_holds, HM ++ `successor_holds),
      (N ++ `ramifiedComponent_holds, HM ++ `guard_iff),
      (N ++ `ramifiedComponent_holds, N ++ `angleH_phaseLift),
      (N ++ `ramifiedComponent_holds, N ++ `phaseLift_le),
      (N ++ `ramifiedComponent_holds, N ++ `norm_source),
      (N ++ `ramifiedComponent_holds, N ++ `budget_lt_one),
      (N ++ `ramifiedChild_holds, N ++ `point_generic),
      (N ++ `ramifiedChild_holds, HM ++ `successor_holds),
      (N ++ `ramifiedChild_holds, HM ++ `inverse_holds),
      (N ++ `ramifiedChild_holds, HM ++ `guard_iff),
      (N ++ `ramifiedChild_holds, N ++ `budget_lt_one),
      (N ++ `ramifiedChild_holds, FH ++ `toPair_injective),
      (N ++ `ramifiedPhaseFullLiteral_holds, N ++ `ramifiedPhase_holds),
      (N ++ `ramifiedHatchComponentFullLiteral_holds, N ++ `ramifiedComponent_holds),
      (N ++ `ramifiedChildParameterFullLiteral_holds, N ++ `ramifiedChild_holds)] do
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
  let mut stack : Array Name := #[N ++ `ramifiedPhase_holds, N ++ `ramifiedComponent_holds,
    N ++ `ramifiedChild_holds, N ++ `ramifiedPhaseFullLiteral_holds, N ++ `ramifiedHatchComponentFullLiteral_holds,
    N ++ `ramifiedChildParameterFullLiteral_holds]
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
  liftIO <| IO.println "TYPE_II_RAMIFIED_HATCH_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TYPE_II_RAMIFIED_HATCH_ALL_OWNED_STD3_SAFETY_PASS"

namespace Poincare4D.ActualTypeIIRamifiedHatchAudit

theorem phase_iff_fullLiteral :
    Poincare4D.ActualTypeIIRamifiedHatch.originalRamifiedPhaseTarget ↔
      Poincare4D.ActualTypeIIRamifiedHatch.originalRamifiedPhaseFullLiteralTarget := Iff.rfl

theorem component_iff_fullLiteral :
    Poincare4D.ActualTypeIIRamifiedHatch.originalRamifiedHatchComponentTarget ↔
      Poincare4D.ActualTypeIIRamifiedHatch.originalRamifiedHatchComponentFullLiteralTarget := Iff.rfl

theorem child_iff_fullLiteral :
    Poincare4D.ActualTypeIIRamifiedHatch.originalRamifiedChildParameterTarget ↔
      Poincare4D.ActualTypeIIRamifiedHatch.originalRamifiedChildParameterFullLiteralTarget := Iff.rfl

end Poincare4D.ActualTypeIIRamifiedHatchAudit

#print axioms Poincare4D.ActualTypeIIRamifiedHatch.ramifiedPhase_holds
#print axioms Poincare4D.ActualTypeIIRamifiedHatch.ramifiedComponent_holds
#print axioms Poincare4D.ActualTypeIIRamifiedHatch.ramifiedChild_holds
#print axioms Poincare4D.ActualTypeIIRamifiedHatch.ramifiedPhaseFullLiteral_holds
#print axioms Poincare4D.ActualTypeIIRamifiedHatch.ramifiedHatchComponentFullLiteral_holds
#print axioms Poincare4D.ActualTypeIIRamifiedHatch.ramifiedChildParameterFullLiteral_holds
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for n in [`Poincare4D.ActualTypeIIRamifiedHatchAudit.phase_iff_fullLiteral,
      `Poincare4D.ActualTypeIIRamifiedHatchAudit.component_iff_fullLiteral,
      `Poincare4D.ActualTypeIIRamifiedHatchAudit.child_iff_fullLiteral] do
    let some ci := env.find? n | throwError "Missing definitional equivalence {n}"
    let axs ← collectAxioms ci.name
    unless axs.all allowed.contains do throwError "Equivalence uses nonstandard axioms: {axs}"
    match ci with
    | .thmInfo v =>
      unless v.value.getUsedConstants.contains `Iff.rfl do throwError "{n} is not by Iff.rfl"
    | _ => throwError "{n} is not a theorem"
  liftIO <| IO.println "TYPE_II_RAMIFIED_HATCH_THREE_RAW_FULL_LITERAL_DEFEQ_PASS"
  liftIO <| IO.println "TYPE_II_RAMIFIED_HATCH_COMPONENTS_AND_CHILD_CONSUME_SAME_SUCCESSOR_PASS"
  liftIO <| IO.println "TYPE_II_RAMIFIED_HATCH_EXACT_LITERAL_CONSUMERS_PASS"
