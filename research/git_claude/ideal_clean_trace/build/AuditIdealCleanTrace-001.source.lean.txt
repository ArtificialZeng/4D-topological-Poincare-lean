import IdealCleanTrace
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let W := `Poincare4D.BingShrinking.Whitehead
  let OC := `Poincare4D.ActualDesignOpenCharts
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealCleanTraceTarget, `IdealStep, `IdealCleanTrace]
  let ownedNames : Array Name := Id.run do
    let mut acc : Array Name := #[]
    for i in [0:env.header.moduleNames.size] do
      if owned.contains env.header.moduleNames[i]! then
        acc := acc ++ env.header.moduleData[i]!.constNames
    return acc
  let mut count := 0
  for n in ownedNames do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
    count := count + 1
  let p := N ++ `idealCleanTrace_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealCleanTraceTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  -- consumed accepted declarations come from their true modules
  for (n, m) in #[
      (W ++ `tubeChart, `WhiteheadTube),
      (W ++ `stageT, `WhiteheadSpanningDiskSlice),
      (W ++ `slice_generic, `WhiteheadSpanningDiskSlice),
      (W ++ `tubeChart_arcI, `WhiteheadSpanningDiskTube),
      (W ++ `tubeChart_arcIII, `WhiteheadSpanningDiskTube),
      (W ++ `norm_tubeChart_le_seventeen_sixtyfourths, `WhiteheadRotationPair),
      (W ++ `mem_tubeChart_source, `WhiteheadTube),
      (W ++ `frameMap, `TubeCharts),
      (OC ++ `gaugeH, `DesignOpenCharts),
      (OC ++ `twistH, `DesignOpenCharts),
      (OC ++ `conjH, `DesignOpenCharts),
      (OC ++ `affH, `DesignOpenCharts),
      (OC ++ `childA, `DesignOpenCharts),
      (OC ++ `childC, `DesignOpenCharts),
      (OC ++ `stepChart, `DesignOpenCharts),
      (`Poincare4D.ActualTypeIIHatchMeridian.childA_eq, `TypeIIHatchMeridian),
      (`Poincare4D.ActualTypeIIHatchMeridian.childC_eq, `TypeIIHatchMeridian),
      (`Poincare4D.ActualDepthDesign.ancestor, `DepthTubes)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing consumed declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- direct consumption, following generated auxiliary declarations
  let body (n : Name) : Option (Array Name) :=
    match env.find? n with
    | some (.thmInfo v) => some v.value.getUsedConstants
    | some (.defnInfo v) => some v.value.getUsedConstants
    | _ => none
  let uses (a b : Name) : CommandElabM Unit := do
    let some b0 := body a | throwError "Missing body {a}"
    let mut acc := b0
    let mut todo := b0.filter (fun c => a.isPrefixOf c && c != a)
    let mut done : Array Name := #[a]
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if done.contains c then continue
      done := done.push c
      if let some bc := body c then
        acc := acc ++ bc
        todo := todo ++ bc.filter (fun d => a.isPrefixOf d && !done.contains d)
    unless acc.contains b do throwError "{a} does not consume {b}"
  uses (N ++ `idealStep) (W ++ `tubeChart)
  uses (N ++ `idealStep) (OC ++ `gaugeH)
  uses (N ++ `idealStep) (OC ++ `twistH)
  uses (N ++ `idealStep) (OC ++ `conjH)
  uses (N ++ `idealStep) (OC ++ `affH)
  uses (N ++ `idealStep_slice) (W ++ `slice_generic)
  uses (N ++ `tubeChart_arcPar) (W ++ `tubeChart_arcI)
  uses (N ++ `tubeChart_arcPar) (W ++ `tubeChart_arcIII)
  uses (N ++ `norm_core_le) (W ++ `norm_tubeChart_le_seventeen_sixtyfourths)
  uses (N ++ `relIdeal_slice) (N ++ `idealStep_slice)
  uses (N ++ `relIdeal_meridian) (N ++ `idealStep_meridian)
  uses (N ++ `idealCleanTrace_holds) (N ++ `relIdeal_slice)
  uses (N ++ `idealCleanTrace_holds) (N ++ `relIdeal_meridian)
  uses (N ++ `idealCleanTrace_holds) (N ++ `relIdeal_cousins)
  uses (N ++ `idealCleanTrace_holds) (N ++ `relIdeal_nest)
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_CLEAN_TRACE_EXACT_FROZEN_TYPE_OWNED_STD3_SAFETY_PASS"

#print axioms Poincare4D.IdealDesign.idealCleanTrace_holds
