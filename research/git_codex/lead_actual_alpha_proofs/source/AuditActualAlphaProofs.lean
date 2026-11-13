import ActualAlphaRecognition
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualAlphaDesign
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let modules : Array Name := #[`ActualAlphaTree, `ActualAlphaCarrierGeometry,
    `ActualAlphaRepresentatives, `ActualAlphaDesignQuotient, `ActualAlphaRecognition]
  let mut owned : Array Name := #[]
  for moduleName in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == moduleName then
        found := true
        let names := env.header.moduleData[i]!.constNames
        owned := owned ++ names
        liftIO <| IO.println s!"OWNED {moduleName} {names.size}"
    unless found do throwError "Missing owned module {moduleName}"
  for n in owned do
    let some ci := env.find? n | throwError "Unknown owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed implementation {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
  let roots := #[N ++ `treePathDesignOf_holds, N ++ `actualAlphaDesignQuotient_holds,
    N ++ `actualAlphaRecognition_holds]
  for (p,t,m) in #[(roots[0]!,N ++ `treePathDesignOfTarget,`ActualAlphaTreeTarget),
      (roots[1]!,N ++ `actualAlphaDesignQuotientTarget,`ActualAlphaDesignQuotientTarget),
      (roots[2]!,N ++ `actualAlphaRecognitionTarget,`ActualAlphaRecognitionTarget)] do
    let some (.thmInfo ci) := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "Proof lacks the EXACT frozen type: {p}"
    unless owned.contains p do throwError "Owned enumeration misses proof {p}"
    let some idx := env.getModuleIdxFor? t | throwError "Unknown target origin {t}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Wrong target origin {t}"
  -- Resolve every constant in types, values and recursor reduction rules.
  -- This walk throws on missing references independently of collectAxioms.
  let walk (initial : Array Name) : CommandElabM (Std.HashSet Name) := do
    let mut todo := initial.map (fun n => (n,n))
    let mut seen : Std.HashSet Name := {}
    while !todo.isEmpty do
      let (n,parent) := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      let some ci := env.find? n | throwError "UNKNOWN CONSTANT {n} referenced by {parent}"
      seen := seen.insert n
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard closure axiom {n}"
      let mut deps := ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        deps := deps ++ value.getUsedConstants
      if let .recInfo value := ci then
        for rule in value.rules do
          deps := deps.push rule.ctor ++ rule.rhs.getUsedConstants
      if let .inductInfo value := ci then
        deps := deps ++ value.all.toArray ++ value.ctors.toArray
      todo := todo ++ (deps.filter (fun k => !seen.contains k)).map (fun k => (k,n))
    return seen
  let mut rejected := false
  try
    let _ ← walk #[`ActualAlphaProofsAudit_UnknownSentinel]
  catch _ => rejected := true
  unless rejected do throwError "Unknown-constant negative control failed"
  liftIO <| IO.println "UNKNOWN_CONSTANT_NEGATIVE_CONTROL_PASS"
  let allOwned ← walk owned
  liftIO <| IO.println s!"ALL_OWNED_CLOSURE {allOwned.size}"
  for root in roots do
    let closure ← walk #[root]
    liftIO <| IO.println s!"ROOT_CLOSURE {root} {closure.size}"
    if root == N ++ `actualAlphaRecognition_holds then
      unless closure.contains `Poincare4D.IdealHandleModel.idealTheorem81_holds do
        throwError "Recognition does not consume idealTheorem81_holds"
  let some idx := env.getModuleIdxFor? `Poincare4D.IdealHandleModel.idealTheorem81_holds
    | throwError "Missing ideal supplier"
  unless env.header.moduleNames[idx.toNat]! == `IdealTheorem81 do throwError "Wrong ideal supplier module"
  liftIO <| IO.println s!"OWNED_TOTAL {owned.size}"
  liftIO <| IO.println "ACTUAL_ALPHA_EXACT_FROZEN_TYPES_SAFE_STD3_EXPLICIT_CLOSURE_PASS"

#print axioms Poincare4D.ActualAlphaDesign.treePathDesignOf_holds
#print axioms Poincare4D.ActualAlphaDesign.actualAlphaDesignQuotient_holds
#print axioms Poincare4D.ActualAlphaDesign.actualAlphaRecognition_holds
