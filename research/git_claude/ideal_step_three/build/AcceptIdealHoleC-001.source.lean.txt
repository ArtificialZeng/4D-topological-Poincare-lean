import IdealStepThreeTarget
import RelLevelPair
import IdealHoleC
import Lean

/-!
# The lead's acceptance gate for (C′)

`idealHoleC_holds` was proved by a worker session in the scope
`codex-2/research/git_codex/lead_ideal_hole_c` (`agent/codex-2 5a6598778`). This module is compiled in the lead's
environment (the lead's objects first, the worker's objects last) and THROWS unless the worker's theorem has
exactly the lead's frozen type, the frozen target and the level criterion come from the lead's modules, and every
constant of the worker's modules is safe and on the three standard axioms.
-/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let isWorker (m : Name) : Bool :=
    m == `IdealHoleC || m == `HoleCharts || m.toString.startsWith "HoleC"
  let mut workerMods : Array Name := #[]
  let mut workerNames : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if isWorker m then
      workerMods := workerMods.push m
      workerNames := workerNames ++ env.header.moduleData[i]!.constNames
  if workerMods.size < 10 then throwError "Too few worker modules found: {workerMods}"
  let mut count := 0
  for n in workerNames do
    let some ci := env.find? n | throwError "Missing worker constant {n}"
    if ci.isAxiom then throwError "Worker axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
    count := count + 1
  let p := N ++ `idealHoleC_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealHoleCTarget) do throwError "{p} does not have the frozen target type"
  unless workerNames.contains p do throwError "The proof is not in the worker modules"
  for (n, m) in #[
      (N ++ `idealHoleCTarget, `IdealStepThreeTarget),
      (N ++ `holeSet, `IdealStepThreeTarget),
      (N ++ `IsHoleCQuotient, `IdealHoleConeTarget),
      (N ++ `IsHoleModQuotient, `IdealHoleConeTarget),
      (N ++ `HoleCRel, `IdealHoleConeTarget),
      (N ++ `HoleModRel, `IdealHoleConeTarget),
      (`Poincare4D.RelLevelStages.relLevelPair_holds, `RelLevelPair),
      (`Poincare4D.RelLevelStages.relLevelPairTarget, `RelLevelPairTarget)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Declaration not from the lead's module: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- the proof consumes the level criterion for pairs, through the worker's own declarations
  let body (n : Name) : Option (Array Name) :=
    match env.find? n with
    | some (.thmInfo v) => some v.value.getUsedConstants
    | some (.defnInfo v) => some v.value.getUsedConstants
    | _ => none
  let some b0 := body p | throwError "Missing body {p}"
  let mut acc := b0
  let mut todo := b0.filter (fun c => workerNames.contains c && c != p)
  let mut done : Array Name := #[p]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if done.contains c then continue
    done := done.push c
    if let some bc := body c then
      acc := acc ++ bc
      todo := todo ++ bc.filter (fun d => workerNames.contains d && !done.contains d)
  unless acc.contains `Poincare4D.RelLevelStages.relLevelPair_holds do
    throwError "{p} does not consume relLevelPair_holds"
  liftIO <| IO.println s!"WORKER_MODULES\t{workerMods.size}\tCONSTANTS\t{count}"
  liftIO <| IO.println "LEAD_ACCEPT_IDEAL_HOLE_C_EXACT_FROZEN_TYPE_STD3_PASS"

#print axioms Poincare4D.IdealDesign.idealHoleC_holds
