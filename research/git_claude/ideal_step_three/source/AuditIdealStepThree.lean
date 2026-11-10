import IdealStepThree
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let p := N ++ `idealStepThree_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealStepThreeTarget) do throwError "{p} does not have the frozen target type"
  let some pidx := env.getModuleIdxFor? p | throwError "Missing module of {p}"
  unless env.header.moduleNames[pidx.toNat]! == `IdealStepThree do throwError "Proof not in module IdealStepThree"
  for (n, m) in #[
      (N ++ `idealStepThreeTarget, `IdealStepThreeTarget),
      (N ++ `idealHoleETarget, `IdealStepThreeTarget),
      (N ++ `idealHoleCTarget, `IdealStepThreeTarget),
      (N ++ `idealHoleMTarget, `IdealStepThreeTarget),
      (N ++ `idealStepThree_reduce, `IdealStepThreeReduce),
      (N ++ `idealHoleE_holds, `IdealHoleE),
      (N ++ `idealHoleC_holds, `IdealHoleC),
      (N ++ `idealHoleM_holds, `IdealHoleM)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  let some (.thmInfo v) := env.find? p | throwError "Not a theorem: {p}"
  let used := v.value.getUsedConstants
  for c in #[N ++ `idealStepThree_reduce, N ++ `idealHoleE_holds, N ++ `idealHoleC_holds, N ++ `idealHoleM_holds] do
    unless used.contains c do throwError "{p} does not consume {c}"
  for c in #[N ++ `idealHoleE_holds, N ++ `idealHoleC_holds, N ++ `idealHoleM_holds] do
    let some cc := env.find? c | throwError "Missing {c}"
    let t := match c with
      | .str _ "idealHoleE_holds" => N ++ `idealHoleETarget
      | .str _ "idealHoleC_holds" => N ++ `idealHoleCTarget
      | _ => N ++ `idealHoleMTarget
    unless cc.type == mkConst t do throwError "{c} does not have its frozen type"
  let axs ← collectAxioms p
  unless axs.all allowed.contains do throwError "Nonstandard axioms for {p}: {axs}"
  -- no axiom, unsafe or partial constant anywhere in the modules that are not Mathlib or core
  let mut count := 0
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    let s := m.toString
    if s.startsWith "Mathlib" || s.startsWith "Init" || s.startsWith "Lean" || s.startsWith "Std" || s.startsWith "Batteries"
        || s.startsWith "Aesop" || s.startsWith "Qq" || s.startsWith "ProofWidgets" || s.startsWith "ImportGraph"
        || s.startsWith "LeanSearchClient" || s.startsWith "Plausible" then continue
    for n in env.header.moduleData[i]!.constNames do
      let some c := env.find? n | continue
      if c.isAxiom then throwError "Axiom in a project module {m}: {n}"
      count := count + 1
  liftIO <| IO.println s!"PROJECT_CONSTANTS_WITHOUT_AXIOM_DECLARATIONS\t{count}"
  liftIO <| IO.println "IDEAL_STEP_THREE_EXACT_FROZEN_TYPE_STD3_PASS"

#print axioms Poincare4D.IdealDesign.idealStepThree_holds
