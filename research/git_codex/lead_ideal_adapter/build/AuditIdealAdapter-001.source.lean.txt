import ActualIdealRootComparison
import Lean

/-! Kernel/provenance gate for every mathematical declaration in this packet.
A single shared dependency walk checks the union of the transitive closures of
ALL owned declarations. Therefore each individual closure has only allowed axioms;
private/generated declarations are included. No name-based sampling is used. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealAdapter
  let owned : Array Name := #[`IdealOneStepAdapterTarget, `IdealTreeAdapterTarget,
    `IdealDecompositionAdapterTarget, `ActualIdealRootComparisonTarget,
    `IdealOneStepAdapter, `IdealTreePaths, `IdealStandardPasting,
    `IdealParameterAdapter, `IdealRootAdapter, `IdealDecompositionAdapter, `ActualIdealRootComparison]
  let targetOrigins : Array (Name × Name) := #[
    (N ++ `oneStepAdapterTarget, `IdealOneStepAdapterTarget),
    (N ++ `treePathDesignTarget, `IdealTreeAdapterTarget),
    (N ++ `treeTubeAdapterTarget, `IdealTreeAdapterTarget),
    (N ++ `decompositionAdapterTarget, `IdealDecompositionAdapterTarget),
    (N ++ `actualIdealRootComparisonTarget, `ActualIdealRootComparisonTarget)]
  for (n, m) in targetOrigins do
    let some idx := env.getModuleIdxFor? n | throwError "Missing frozen target: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Wrong target origin: {n}"
    liftIO <| IO.println s!"TARGET_ORIGIN {n} {m}"
  for (p, t) in #[
      (N ++ `oneStepAdapter_holds, N ++ `oneStepAdapterTarget),
      (N ++ `treePathDesign_holds, N ++ `treePathDesignTarget),
      (N ++ `treeTubeAdapter_holds, N ++ `treeTubeAdapterTarget),
      (N ++ `decompositionAdapter_holds, N ++ `decompositionAdapterTarget),
      (N ++ `actualIdealRootComparison_holds, N ++ `actualIdealRootComparisonTarget)] do
    let some ci := env.find? p | throwError "Missing proof: {p}"
    let .thmInfo _ := ci | throwError "Not a theorem: {p}"
    unless ci.type == mkConst t do throwError "Proof does not have exact frozen type: {p}"
    liftIO <| IO.println s!"EXACT_FROZEN_TYPE {p} {t}"
  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  let mut privateCount := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if owned.contains m then
        if ci.isAxiom then throwError "Owned axiom: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy declaration: {n}"
        roots := roots.push n
        counts := counts.insert m (counts.getD m 0 + 1)
        if isPrivateName n || n.isInternalDetail then privateCount := privateCount + 1
  for m in owned do
    if counts.getD m 0 == 0 then throwError "No owned declarations found for module {m}"
    liftIO <| IO.println s!"ALL_OWNED_SAFE {m} {counts.getD m 0}"
  -- Traverse types AND bodies, including opaque proofs and inductive constructors.
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing transitive dependency: {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard transitive axiom: {n}"
      axioms := axioms.insert n
    todo := todo ++ ci.type.getUsedConstants
    match ci with
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => for c in v.ctors do todo := todo.push c
    | _ => pure ()
  for ax in axioms.toArray do liftIO <| IO.println s!"ALLOWED_TRANSITIVE_AXIOM {ax}"
  liftIO <| IO.println s!"ALL_OWNED_STD3 {roots.size} PRIVATE_OR_GENERATED {privateCount} CLOSURE {seen.size}"
  -- Semantic consumption: follow bodies of ANY owned auxiliary declaration,
  -- rather than merely checking the imports or the top theorem's immediate body.
  for (p, required) in #[
      (N ++ `decompositionAdapter_holds, `Poincare4D.ActualDesignDecomposition.decompositionHomeomorph_holds),
      (N ++ `actualIdealRootComparison_holds, `Poincare4D.ActualDesignDecomposition.rootDecomposition_holds),
      (N ++ `actualIdealRootComparison_holds, N ++ `decompositionAdapter_holds)] do
    let mut work : Array Name := #[p]
    let mut visited : Std.HashSet Name := {}
    let mut found := false
    while !work.isEmpty do
      let n := work.back!
      work := work.pop
      if visited.contains n then continue
      visited := visited.insert n
      let some ci := env.find? n | throwError "Missing consumption dependency: {n}"
      let body : Array Name := match ci with
        | .defnInfo v => v.value.getUsedConstants
        | .thmInfo v => v.value.getUsedConstants
        | .opaqueInfo v => v.value.getUsedConstants
        | _ => #[]
      if body.contains required then found := true
      for c in body do
        if let some idx := env.getModuleIdxFor? c then
          if owned.contains env.header.moduleNames[idx.toNat]! then work := work.push c
    unless found do throwError "Required theorem not consumed: {p} must use {required}"
    liftIO <| IO.println s!"CONSUMES {p} {required}"
  liftIO <| IO.println "AUDIT_IDEAL_ADAPTER_PASS"
