import IdealHoleE
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealStepThreeTarget, `IdealHoleE]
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
  for t in #[`idealHoleETarget, `idealHoleCTarget, `idealHoleMTarget, `idealStepThreeTarget, `holeSet] do
    let some tidx := env.getModuleIdxFor? (N ++ t) | throwError "Missing frozen declaration {t}"
    unless env.header.moduleNames[tidx.toNat]! == `IdealStepThreeTarget do
      throwError "Frozen declaration not in the frozen module: {t}"
  let body (n : Name) : Option (Array Name) :=
    match env.find? n with
    | some (.thmInfo v) => some v.value.getUsedConstants
    | some (.defnInfo v) => some v.value.getUsedConstants
    | _ => none
  let closure (a : Name) : CommandElabM (Array Name) := do
    let some b0 := body a | throwError "Missing body {a}"
    let mut acc := b0
    let mut todo := b0.filter (fun c => ownedNames.contains c && c != a)
    let mut done : Array Name := #[a]
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if done.contains c then continue
      done := done.push c
      if let some bc := body c then
        acc := acc ++ bc
        todo := todo ++ bc.filter (fun d => ownedNames.contains d && !done.contains d)
    return acc
  let p := N ++ `idealHoleE_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealHoleETarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  for (n, m) in #[
      (`Poincare4D.QuotientShrink.quotientShrink_holds, `QuotientShrink),
      (`Poincare4D.PieceSmall.pieceSmall_holds, `PieceSmall),
      (N ++ `branchWh_holds, `BranchWh),
      (N ++ `disk_in_tube, `IdealHoleCone),
      (N ++ `IsHoleCQuotient, `IdealHoleConeTarget),
      (N ++ `HoleCRel, `IdealHoleConeTarget)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing consumed declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  let acc ← closure p
  for n in #[`Poincare4D.QuotientShrink.quotientShrink_holds, `Poincare4D.PieceSmall.pieceSmall_holds,
      N ++ `branchWh_holds] do
    unless acc.contains n do throwError "{p} does not consume {n}"
  -- suppliers named by their last component; their modules are printed
  for s in #["diskShrink_holds", "restrictHomeo_holds", "idealLemma81_holds", "idealStepOne_holds",
      "nearHomeomorphismRel_of_countableNull_of_starLike"] do
    let hits := acc.filter (fun c => c.toString.endsWith s)
    if hits.isEmpty then throwError "{p} does not consume a supplier named {s}"
    for c in hits do
      if let some idx := env.getModuleIdxFor? c then
        liftIO <| IO.println s!"SUPPLIER\t{c}\t{env.header.moduleNames[idx.toNat]!}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_HOLE_E_EXACT_FROZEN_TYPE_OWNED_STD3_PASS"

#print axioms Poincare4D.IdealDesign.idealHoleE_holds
