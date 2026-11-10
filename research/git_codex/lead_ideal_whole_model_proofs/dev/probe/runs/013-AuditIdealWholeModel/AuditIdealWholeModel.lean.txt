import IdealAmbientLocalization
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealWholeModel
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealCompactAssembly, `IdealAmbientRelation,
    `SupportedQuotientTopology, `QuotientComparison, `MajorantLocalization,
    `IdealAmbientCore, `IdealAmbientLocalization]
  let mut names : Array Name := #[]
  for m in owned do
    let mut seen := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        seen := true
        let ns := env.header.moduleData[i]!.constNames
        names := names ++ ns
        liftIO <| IO.println s!"OWNED\t{m}\t{ns.size}"
    unless seen do throwError "Missing owned module {m}"
  for n in names do
    let some ci := env.find? n | throwError "Missing constant {n}"
    if ci.isAxiom then throwError "Owned axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
  for (p,t,m) in #[
      (N ++ `idealCompactAssembly_holds,N ++ `idealCompactAssemblyTarget,`IdealCompactAssemblyTarget),
      (N ++ `idealAmbientRelation_holds,N ++ `idealAmbientRelationTarget,`IdealAmbientRelationTarget),
      (N ++ `idealAmbientLocalization_holds,N ++ `idealAmbientLocalizationTarget,`IdealAmbientLocalizationTarget)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "Proof has not exactly frozen type: {p}"
    unless names.contains p do throwError "Owned enumeration misses {p}"
    let some idx := env.getModuleIdxFor? t | throwError "Missing target {t}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Target module replaced: {t}"
  let frozen := "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_whole_model"
  for (m,srcHash,objHash) in #[
      (`IdealCompactAssemblyTarget,"8f68c4b8d786a326d55cd506e570cec04d81f0e73ad46e849ffa0486a8b4696c","a86822a62a7b09ea293b7a609bf987bf190b6ce42ff33dddc3965cf74eebcff8"),
      (`IdealAmbientRelationTarget,"7360ee19bdeedc5905e1989cfd527779db5ace8a8ced54afaeb9a6a642f358a6","fd67ab0ecc0ac8bb6e5ed843ea0e2a047ea15b47a36891c1c300a4b6f74924a3"),
      (`IdealAmbientLocalizationTarget,"033fb046700312d8aaa61904306236a8554f22d4f7c0f6aedfee1310e23d0f41","a984ae7b7eaf5888d1fc3c4f02cb877a79373316ccacf4c343006f6057e95814")] do
    let actual ← liftIO <| Lean.findOLean m
    let expected := frozen ++ "/objects/" ++ m.toString ++ ".olean"
    unless actual.toString == expected do throwError "Frozen module loaded from wrong path: {actual}"
    for (path,hash) in #[(frozen ++ "/source/" ++ m.toString ++ ".lean",srcHash),(expected,objHash)] do
      let o ← liftIO <| IO.Process.output {cmd := "/usr/bin/shasum", args := #["-a","256",path]}
      unless o.exitCode == 0 && o.stdout.startsWith (hash ++ " ") do
        throwError "Frozen source/object hash mismatch: {path}"
  let body (n : Name) : Array Name :=
    match env.find? n with
    | some (.thmInfo v) => v.value.getUsedConstants
    | some (.defnInfo v) => v.value.getUsedConstants
    | some (.opaqueInfo v) => v.value.getUsedConstants
    | _ => #[]
  let uses (a b : Name) : CommandElabM Unit := do
    let mut todo : Array Name := #[a]
    let mut done : Array Name := #[]
    let mut found := false
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if done.contains c then continue
      done := done.push c
      let children := body c
      if children.contains b then found := true
      todo := todo ++ children.filter (fun d => names.contains d && !done.contains d)
    unless found do throwError "Transitive owned dependency missing: {a} -> {b}"
  uses (N ++ `idealAmbientLocalization_holds) (N ++ `idealCompactAssembly_holds)
  uses (N ++ `idealAmbientLocalization_holds) (N ++ `idealAmbientRelation_holds)
  uses (N ++ `idealCompactAssembly_holds) `Poincare4D.IdealDesign.idealAssembly_holds
  for t in #[N ++ `idealCompactAssemblyTarget,N ++ `idealAmbientLocalizationTarget] do
    unless (body t).contains `Poincare4D.IdealDesign.idealStepThreeTarget do
      throwError "Step 3 hypothesis disappeared from {t}"
  liftIO <| IO.println s!"OWNED_TOTAL\t{names.size}"
  liftIO <| IO.println "EXACT_FROZEN_TYPES_PATHS_HASHES_ALL_OWNED_SAFE_STD3_CONSUMPTION_PASS"

#print axioms Poincare4D.IdealWholeModel.idealCompactAssembly_holds
#print axioms Poincare4D.IdealWholeModel.idealAmbientRelation_holds
#print axioms Poincare4D.IdealWholeModel.idealAmbientLocalization_holds
