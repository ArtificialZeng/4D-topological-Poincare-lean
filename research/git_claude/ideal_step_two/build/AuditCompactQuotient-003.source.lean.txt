import CompactQuotient
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.CompactQuotient
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CompactQuotientTarget, `CompactQuotient]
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
  let p := N ++ `compactQuotient_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `compactQuotientTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  let some tidx := env.getModuleIdxFor? (N ++ `compactQuotientTarget) | throwError "Missing target"
  unless env.header.moduleNames[tidx.toNat]! == `CompactQuotientTarget do throwError "Target not in the frozen module"
  -- every imported module other than the two owned ones is a Mathlib, Batteries, Aesop, Lean core, ... module
  for m in env.header.moduleNames do
    unless owned.contains m || m == `AuditCompactQuotient do
      let r := m.getRoot
      unless #[`Mathlib, `Batteries, `Aesop, `Init, `Lean, `Std, `Qq, `ProofWidgets, `Plausible, `LeanSearchClient,
          `ImportGraph, `Lake, `Archive, `Counterexamples].contains r do
        throwError "Unexpected imported module: {m}"
  for (n, m) in #[
      (`TopologicalSpace.metrizableSpace_of_t3_secondCountable, `Mathlib.Topology.Metrizable.Urysohn),
      (`TopologicalSpace.metrizableSpaceMetric, `Mathlib.Topology.Metrizable.Uniformity),
      (`normal_separation, `Mathlib.Topology.Separation.Regular),
      (`Quotient.compactSpace, `Mathlib.Topology.Compactness.Compact)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing consumed declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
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
  uses (N ++ `compactQuotient_holds) (N ++ `exists_compactQuotient)
  uses (N ++ `compactQuotient_holds) (N ++ `isClosed_familyRel)
  uses (N ++ `compactQuotient_holds) (N ++ `familyRel_equivalence)
  uses (N ++ `compactQuotient_holds) (N ++ `exists_factor)
  uses (N ++ `exists_compactQuotient) (N ++ `t2Space_quotient)
  uses (N ++ `exists_compactQuotient) (N ++ `secondCountable_quotient)
  uses (N ++ `exists_compactQuotient) `TopologicalSpace.metrizableSpace_of_t3_secondCountable
  uses (N ++ `exists_compactQuotient) `TopologicalSpace.metrizableSpaceMetric
  uses (N ++ `t2Space_quotient) (N ++ `isClosedMap_mk)
  uses (N ++ `t2Space_quotient) `normal_separation
  uses (N ++ `secondCountable_quotient) (N ++ `isClosedMap_mk)
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "COMPACT_QUOTIENT_EXACT_FROZEN_TYPE_OWNED_STD3_MATHLIB_ONLY_PASS"

#print axioms Poincare4D.CompactQuotient.compactQuotient_holds
