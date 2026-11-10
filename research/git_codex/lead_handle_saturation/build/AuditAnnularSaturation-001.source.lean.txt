import AnnularSaturation
import Lean

/-! All owned mathematical declarations, including private/generated constants,
are checked. A shared dependency traversal checks the union of ALL their types
and bodies, so every individual axiom closure is a subset of the allowed set. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealHandleModel
  let proofName := N ++ `annularSaturation_holds
  let targetName := N ++ `annularSaturationTarget
  let some proofInfo := env.find? proofName | throwError "Missing proof {proofName}"
  let .thmInfo _ := proofInfo | throwError "Endpoint is not a theorem: {proofName}"
  unless proofInfo.type == mkConst targetName do throwError "Endpoint does not have exactly the frozen type"
  liftIO <| IO.println s!"EXACT_FROZEN_TYPE {proofName} {targetName}"
  for (n, m) in #[
      (targetName, `IdealHandleTargets),
      (N ++ `annularDomain, `IdealHandleModel),
      (N ++ `AdmissibleDesign, `IdealHandleDecomposition),
      (`Poincare4D.IdealWholeModel.AmbientMinusGen, `IdealAmbientRelationTarget),
      (`Poincare4D.IdealWholeModel.AmbientMinusRel, `IdealAmbientRelationTarget)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing frozen declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Wrong frozen declaration origin: {n}"
    liftIO <| IO.println s!"FROZEN_ORIGIN {n} {m}"
  let owned : Array Name := #[`AnnularGapBounds, `AnnularSaturation]
  let mut roots : Array Name := #[]
  let mut found : Array Name := #[]
  let mut privateCount := 0
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if owned.contains m then
      found := found.push m
      let names := env.header.moduleData[i]!.constNames
      if names.isEmpty then throwError "Empty owned module: {m}"
      roots := roots ++ names
      liftIO <| IO.println s!"OWNED_MODULE {m} {names.size}"
  unless owned.all found.contains do throwError "Missing owned modules: {found}"
  for n in roots do
    let some ci := env.find? n | throwError "Missing owned constant: {n}"
    if ci.isAxiom then throwError "Owned axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Prohibited declaration: {n}"
    if isPrivateName n || n.isInternalDetail then privateCount := privateCount + 1
    liftIO <| IO.println s!"OWNED_SAFE {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  let mut axs : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing transitive dependency: {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard transitive axiom: {n}"
      axs := axs.insert n
    todo := todo ++ ci.type.getUsedConstants
    match ci with
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => for c in v.ctors do todo := todo.push c
    | _ => pure ()
  for ax in axs.toArray do liftIO <| IO.println s!"ALLOWED_TRANSITIVE_AXIOM {ax}"
  liftIO <| IO.println s!"ALL_OWNED_SAFE_STD3 {roots.size} PRIVATE_OR_GENERATED {privateCount} CLOSURE {seen.size}"
  -- Check actual use of all three generator lemmas through owned auxiliaries.
  let mut work : Array Name := #[proofName]
  let mut consumed : Std.HashSet Name := {}
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if consumed.contains n then continue
    consumed := consumed.insert n
    let some ci := env.find? n | throwError "Missing body dependency: {n}"
    let body : Array Name := match ci with
      | .thmInfo v => v.value.getUsedConstants
      | .defnInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | _ => #[]
    for c in body do
      if roots.contains c then work := work.push c
  for lemmaName in #[`wh_generator_annular, `disk_generator_annular, `hole_generator_annular] do
    unless consumed.contains (N ++ lemmaName) do throwError "Generator lemma not consumed: {lemmaName}"
    liftIO <| IO.println s!"CONSUMES_GENERATOR {lemmaName}"
  liftIO <| IO.println "ANNULAR_SATURATION_AUDIT_PASS"
