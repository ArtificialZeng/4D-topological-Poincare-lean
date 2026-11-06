import TypeIIHatchMeridianLiteral
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIHatchMeridian
  let W := `Poincare4D.BingShrinking.Whitehead
  let FH := `Poincare4D.ActualTypeIIFirstHeight
  let DT := `Poincare4D.ActualTypeIIDescendantTrace
  let OC := `Poincare4D.ActualDesignOpenCharts
  let DD := `Poincare4D.ActualDepthDesign
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `originalHatchMeridianTarget, `TypeIIHatchMeridianTarget),
    (N ++ `originalUnaryHatchComponentTarget, `TypeIIHatchMeridianTarget),
    (N ++ `originalHatchMeridianFullLiteralTarget, `TypeIIHatchMeridianFullLiteralTarget),
    (N ++ `originalUnaryHatchComponentFullLiteralTarget, `TypeIIHatchMeridianFullLiteralTarget),
    (DT ++ `Desc, `TypeIIDescendantTraceTarget),
    (DT ++ `descPiece, `TypeIIDescendantTraceTarget),
    (FH ++ `hatch, `TypeIIFirstHeightTarget),
    (FH ++ `sourceRead, `TypeIIFirstHeightTarget),
    (FH ++ `heightLift_proj, `TypeIIFirstHeight),
    (FH ++ `toPair_injective, `TypeIIFirstHeight),
    (`Poincare4D.ActualTypeIIStagePlacement.stagePlacement_diskFramedBox, `TypeIIStagePlacement),
    (`Poincare4D.ActualTypeIIDiskFramed.collarNormal_mul_conj, `TypeIIDiskFramed),
    (`Poincare4D.ActualTypeIIOriginalChild.kappa, `TypeIIOriginalChildTarget),
    (`Poincare4D.ActualTypeIIOriginalChild.diskTwist, `TypeIIOriginalChildTarget),
    (`Poincare4D.ActualTwistedLongitudeFraming.relativeFrame, `TwistedFramingTarget),
    (OC ++ `toPair, `DesignOpenChartsTarget),
    (OC ++ `stepChart, `DesignOpenCharts),
    (OC ++ `stepChart_toPair, `DesignOpenCharts),
    (OC ++ `toPair_parameterGauge, `DesignOpenCharts),
    (OC ++ `clampB_of_le, `DesignOpenCharts),
    (OC ++ `childPhase, `DesignOpenCharts),
    (OC ++ `childA, `DesignOpenCharts),
    (OC ++ `childC, `DesignOpenCharts),
    (OC ++ `childHomeo, `DesignOpenCharts),
    (DD ++ `stdPath_ancestor, `DepthTubes),
    (DD ++ `relStd, `DepthTubes),
    (DD ++ `injective_stdPath, `DepthDesignContract),
    (`Poincare4D.CassonDesignRealization.ArbitraryFinite.innerPhaseExtension,
      `Poincare4D.Freedman.Casson.FiniteCancellation.HostNormalPhase),
    (W ++ `slice_generic, `WhiteheadSpanningDiskSlice),
    (W ++ `norm_tubeChart_le, `WhiteheadSpanningDiskSlice),
    (W ++ `stageT, `WhiteheadSpanningDiskSlice),
    (W ++ `spanMap_hatchLow_apply, `WhiteheadSpanningDiskTubeHatch),
    (W ++ `spanMap_hatchHigh_apply, `WhiteheadSpanningDiskTubeHatch),
    (W ++ `tubeChart, `WhiteheadTube),
    (W ++ `mem_tubeChart_source, `WhiteheadTube),
    (W ++ `cA_eq, `WhiteheadTube),
    (W ++ `cB_eq, `WhiteheadTube)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TypeIIHatchMeridianTarget, `TypeIIHatchMeridianFullLiteralTarget,
    `TypeIIHatchMeridian, `TypeIIHatchComponent, `TypeIIHatchMeridianLiteral]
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
  for (p, t) in #[(N ++ `hatchMeridian_holds, N ++ `originalHatchMeridianTarget),
      (N ++ `unaryHatchComponent_holds, N ++ `originalUnaryHatchComponentTarget),
      (N ++ `hatchMeridianFullLiteral_holds, N ++ `originalHatchMeridianFullLiteralTarget),
      (N ++ `unaryHatchComponentFullLiteral_holds, N ++ `originalUnaryHatchComponentFullLiteralTarget)] do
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
      (N ++ `spanMap_hatchMap, W ++ `spanMap_hatchLow_apply),
      (N ++ `spanMap_hatchMap, W ++ `spanMap_hatchHigh_apply),
      (N ++ `read_gauge, `Poincare4D.ActualTypeIIStagePlacement.stagePlacement_diskFramedBox),
      (N ++ `read_gauge, FH ++ `heightLift_proj),
      (N ++ `gauge_eq_hatchParam, `Poincare4D.ActualTypeIIDiskFramed.collarNormal_mul_conj),
      (N ++ `gauge_eq_hatchParam, OC ++ `toPair_parameterGauge),
      (N ++ `gauge_eq_hatchParam, FH ++ `toPair_injective),
      (N ++ `read_hatch, N ++ `read_gauge),
      (N ++ `read_hatch, N ++ `gauge_eq_hatchParam),
      (N ++ `read_hatch, N ++ `spanMap_hatchMap),
      (N ++ `descPiece_eq, N ++ `read_hatch),
      (N ++ `descPiece_eq, DD ++ `stdPath_ancestor),
      (N ++ `descPiece_eq, DD ++ `injective_stdPath),
      (N ++ `stdPattern_formula, OC ++ `stepChart_toPair),
      (N ++ `stdPattern_split, OC ++ `stepChart_toPair),
      (N ++ `forward_holds, N ++ `stdPattern_formula),
      (N ++ `forward_holds, W ++ `norm_tubeChart_le),
      (N ++ `phase_unclamped, OC ++ `clampB_of_le),
      (N ++ `inverse_holds, N ++ `stdPattern_split),
      (N ++ `inverse_holds, W ++ `mem_tubeChart_source),
      (N ++ `inverse_holds, W ++ `norm_tubeChart_le),
      (N ++ `successor_holds, N ++ `descPiece_eq),
      (N ++ `successor_holds, N ++ `inverse_holds),
      (N ++ `successor_holds, N ++ `hatchMap_injective),
      (N ++ `isometry_diskU, N ++ `diskU_sub),
      (N ++ `isometry_diskU, N ++ `norm_diskU),
      (N ++ `hatchMeridian_holds, N ++ `isometry_diskU),
      (N ++ `hatchMeridian_holds, N ++ `read_hatch),
      (N ++ `hatchMeridian_holds, N ++ `descPiece_eq),
      (N ++ `hatchMeridian_holds, N ++ `forward_holds),
      (N ++ `hatchMeridian_holds, N ++ `phase_unclamped),
      (N ++ `hatchMeridian_holds, N ++ `inverse_holds),
      (N ++ `hatchMeridian_holds, N ++ `successor_holds),
      (N ++ `angle_θ₀, W ++ `cA_eq),
      (N ++ `angle_θ₀, W ++ `cB_eq),
      (N ++ `unaryHatchComponent_holds, N ++ `successor_holds),
      (N ++ `unaryHatchComponent_holds, W ++ `slice_generic),
      (N ++ `unaryHatchComponent_holds, N ++ `childPhase_unary),
      (N ++ `unaryHatchComponent_holds, N ++ `childA_eq),
      (N ++ `unaryHatchComponent_holds, N ++ `childC_eq),
      (N ++ `unaryHatchComponent_holds, N ++ `guard_iff),
      (N ++ `unaryHatchComponent_holds, N ++ `angle_θ₀),
      (N ++ `unaryHatchComponent_holds, N ++ `hatchMap_injective),
      (N ++ `unaryHatchComponent_holds, W ++ `norm_tubeChart_le),
      (N ++ `hatchMeridianFullLiteral_holds, N ++ `hatchMeridian_holds),
      (N ++ `unaryHatchComponentFullLiteral_holds, N ++ `unaryHatchComponent_holds)] do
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
  let mut stack : Array Name := #[N ++ `hatchMeridian_holds, N ++ `unaryHatchComponent_holds,
    N ++ `hatchMeridianFullLiteral_holds, N ++ `unaryHatchComponentFullLiteral_holds]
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
  liftIO <| IO.println "TYPE_II_HATCH_MERIDIAN_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TYPE_II_HATCH_MERIDIAN_ALL_OWNED_STD3_SAFETY_PASS"

namespace Poincare4D.ActualTypeIIHatchMeridianAudit

/-- **Definitional equivalence of the raw and the complete literal** (trace / one step / inverse). -/
theorem meridian_iff_fullLiteral :
    Poincare4D.ActualTypeIIHatchMeridian.originalHatchMeridianTarget ↔
      Poincare4D.ActualTypeIIHatchMeridian.originalHatchMeridianFullLiteralTarget := Iff.rfl

/-- **Definitional equivalence of the raw and the complete literal** (unary components). -/
theorem unary_iff_fullLiteral :
    Poincare4D.ActualTypeIIHatchMeridian.originalUnaryHatchComponentTarget ↔
      Poincare4D.ActualTypeIIHatchMeridian.originalUnaryHatchComponentFullLiteralTarget := Iff.rfl

end Poincare4D.ActualTypeIIHatchMeridianAudit

#print axioms Poincare4D.ActualTypeIIHatchMeridian.hatchMeridian_holds
#print axioms Poincare4D.ActualTypeIIHatchMeridian.unaryHatchComponent_holds
#print axioms Poincare4D.ActualTypeIIHatchMeridian.hatchMeridianFullLiteral_holds
#print axioms Poincare4D.ActualTypeIIHatchMeridian.unaryHatchComponentFullLiteral_holds
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for n in [`Poincare4D.ActualTypeIIHatchMeridianAudit.meridian_iff_fullLiteral,
      `Poincare4D.ActualTypeIIHatchMeridianAudit.unary_iff_fullLiteral] do
    let some ci := env.find? n | throwError "Missing definitional equivalence {n}"
    let axs ← collectAxioms ci.name
    unless axs.all allowed.contains do throwError "Equivalence uses nonstandard axioms: {axs}"
    match ci with
    | .thmInfo v =>
      unless v.value.getUsedConstants.contains `Iff.rfl do throwError "{n} is not by Iff.rfl"
    | _ => throwError "{n} is not a theorem"
  liftIO <| IO.println "TYPE_II_HATCH_MERIDIAN_RAW_FULL_LITERAL_DEFEQ_PASS"
  liftIO <| IO.println "TYPE_II_HATCH_MERIDIAN_UNARY_CONSUMES_SAME_TRACE_PASS"
  liftIO <| IO.println "TYPE_II_HATCH_MERIDIAN_EXACT_LITERAL_CONSUMERS_PASS"
