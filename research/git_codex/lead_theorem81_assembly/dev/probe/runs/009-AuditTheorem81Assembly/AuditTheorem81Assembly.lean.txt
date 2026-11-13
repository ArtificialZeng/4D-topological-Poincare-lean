import IdealTheorem81Conditional
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealHandleModel
  let D := `Poincare4D.IdealDesign
  let W := `Poincare4D.IdealWholeModel
  let owned : Array Name := #[`IdealTheorem81ReductionR2,`IdealTheorem81Conditional]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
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
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard transitive axioms {n}: {axs}"
  let reduction := N ++ `idealTheorem81ReductionR2_holds
  let conditional := N ++ `idealTheorem81_of_annularMajorant
  let conditionalTy ← liftCoreM <| mkArrow (mkConst (N ++ `annularMajorantTarget)) (mkConst (N ++ `idealTheorem81Target))
  for (p,ty) in #[(reduction,mkConst (N ++ `idealTheorem81ReductionR2Target)),
      (conditional,conditionalTy)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == ty do throwError "Proof does not have exactly the requested frozen type: {p}"
    unless names.contains p do throwError "Owned enumeration misses {p}"
  let h := "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_handle_model"
  let a := "/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_handle_annular_majorant"
  for (n,m,root,srcHash,objHash) in #[
      (N ++ `idealTheorem81ReductionR2Target,`IdealTheorem81ReductionR2Target,a,
        "edc7a571132efa160b348c45dfc3b5b5cc64fc0287f135417915a957ac9132c0",
        "a533512086b2d42f845d79c3db34c1099a65d7dbe471494d9379d9323eaa314c"),
      (N ++ `annularMajorantTarget,`AnnularMajorantTarget,a,
        "df8dd3ed265f6ab607cc098efedcb197bd39c53e164da4724305bea3e89f57b5",
        "f47cea0c76d9015a978334ee365140352bd92f4448f42981a8b44340f92cfa62"),
      (N ++ `idealTheorem81Target,`IdealHandleTargets,h,
        "38f7b7e023d1f5a37cfc5ecac4f5763ee04e08454f3d31ad2ce65f8f15ff3c49",
        "e15562bcaca45d5ec9c3b48622f49dc23b775af44ad22d316d7ee77001584ce6")] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing target {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Frozen target origin replaced: {n}"
    let actual ← liftIO <| Lean.findOLean m
    let expected := root ++ "/objects/" ++ m.toString ++ ".olean"
    unless actual.toString == expected do throwError "Frozen module path changed: {actual}"
    for (path,hash) in #[(root ++ "/source/" ++ m.toString ++ ".lean",srcHash),(expected,objHash)] do
      let o ← liftIO <| IO.Process.output {cmd := "/usr/bin/shasum",args := #["-a","256",path]}
      unless o.exitCode == 0 && o.stdout.startsWith (hash ++ " ") do
        throwError "Frozen source/object hash changed: {path}"
  let body (n : Name) : Array Name :=
    match env.find? n with
    | some (.thmInfo v) => v.value.getUsedConstants
    | some (.defnInfo v) => v.value.getUsedConstants
    | some (.opaqueInfo v) => v.value.getUsedConstants
    | _ => #[]
  let uses (p dep : Name) : CommandElabM Unit := do
    let mut todo := #[p]
    let mut done : Array Name := #[]
    let mut found := false
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if done.contains c then continue
      done := done.push c
      let cs := body c
      if cs.contains dep then found := true
      todo := todo ++ cs.filter (fun n => names.contains n && !done.contains n)
    unless found do throwError "Required owned-transitive dependency missing: {p} -> {dep}"
  uses conditional reduction
  for (p,m) in #[(D ++ `idealStepThree_holds,`IdealStepThree),
      (W ++ `idealAmbientRelation_holds,`IdealAmbientRelation),
      (W ++ `idealAmbientLocalization_holds,`IdealAmbientLocalization),
      (N ++ `annularSaturation_holds,`AnnularSaturation),
      (N ++ `typeIIIFlat_holds,`HandleTypeIIIFlat),
      (N ++ `handleQuotientTopology_holds,`HandleQuotientTopology),
      (N ++ `ambientManifold_holds,`AmbientManifold),
      (N ++ `majorantTransport_holds,`MajorantTransport),
      (N ++ `annularCollarGluing_holds,`AnnularCollarGluing),
      (N ++ `singleFlatCellCompletion_holds,`SingleFlatCellCompletion)] do
    let some idx := env.getModuleIdxFor? p | throwError "Missing accepted premise proof {p}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Accepted premise proof origin changed: {p}"
    uses conditional p
    liftIO <| IO.println s!"PREMISE_CONSUMED\t{p}\t{m}"
  liftIO <| IO.println s!"OWNED_TOTAL\t{names.size}"
  liftIO <| IO.println "EXACT_FROZEN_TYPES_ORIGINS_HASHES_ALL_OWNED_SAFE_STD3_TEN_PREMISES_PASS"

#print axioms Poincare4D.IdealHandleModel.idealTheorem81ReductionR2_holds
#print axioms Poincare4D.IdealHandleModel.idealTheorem81_of_annularMajorant
