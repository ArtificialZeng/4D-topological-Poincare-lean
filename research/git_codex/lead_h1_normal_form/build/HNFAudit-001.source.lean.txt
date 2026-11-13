import HNFDomain
import HNFBase
import HNFSiteFacts
import HNFSaturation
import Lean

set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.H1.Handle

/-- The strongest proved endpoint, with its two unresolved analytic hypotheses explicit. -/
theorem HNFAudit_exact_type {P : Type} [TopologicalSpace P] [T2Space P]
    [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
    (hA : hnf_signControlTarget U) (hQ : hnf_coordinatesTarget) : handleNormalFormTarget U :=
  handleNormalFormTarget_of_signControl_coordinates hA hQ

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let root := `Poincare4D.H1.Handle.handleNormalFormTarget_of_signControl_coordinates
  let target := `Poincare4D.H1.Handle.handleNormalFormTarget
  let some (.thmInfo proof) := env.find? root | throwError "MISSING_CONDITIONAL_ENDPOINT"
  let some (.thmInfo expected) := env.find? `HNFAudit_exact_type |
    throwError "MISSING_EXACT_TYPE_WITNESS"
  unless proof.levelParams == expected.levelParams do throwError "UNIVERSE_MISMATCH"
  liftTermElabM do
    unless ← Meta.isDefEq proof.type expected.type do throwError "EXACT_CONDITIONAL_TYPE_MISMATCH"
  let some tidx := env.getModuleIdxFor? target | throwError "MISSING_TARGET_PROVENANCE"
  unless env.header.moduleNames[tidx.toNat]! == `H1HandleTargetR21 do
    throwError "WRONG_FROZEN_TARGET_MODULE"
  let some (.defnInfo _) := env.find? target | throwError "TARGET_NOT_DEFINITION"
  for n in #[`hnf_signControlTarget, `hnf_coordinatesTarget] do
    let n := `Poincare4D.H1.Handle ++ n
    let some (.defnInfo _) := env.find? n | throwError "OPEN_SUPPLIER_NOT_DEFINITION {n}"
  let modules : Array Name := #[`HNFStatements, `HNFAlgebra, `HNFImmersion, `HNFAssembly,
    `HNFDomain, `HNFSiteFacts, `HNFBase, `HNFSaturation]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "EMPTY_OWNED_MODULE {m}"
        owned := owned ++ names
    unless found do throwError "MISSING_OWNED_MODULE {m}"
  let mut localOwned : Array Name := #[]
  for (n, _) in env.constants.toList do
    if (env.getModuleIdxFor? n).isNone then localOwned := localOwned.push n
  owned := owned ++ localOwned
  unless owned.contains root do throwError "UNOWNED_ENDPOINT"
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISALLOWED_OWNED_CONSTANT {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let walk (roots : Array Name) : CommandElabM (Nat × Array Name) := do
    let mut pending := roots
    let mut seen : Std.HashSet Name := {}
    let mut axioms : Array Name := #[]
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      unless seen.contains n do
        seen := seen.insert n
        let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
        if ci.isAxiom then
          unless allowed.contains n do throwError "NONSTANDARD_AXIOM_IN_CLOSURE {n}"
          axioms := axioms.push n
        pending := pending ++ ci.type.getUsedConstants
        if let some value := ci.value? (allowOpaque := true) then
          pending := pending ++ value.getUsedConstants
        match ci with
        | .inductInfo v => pending := pending ++ v.ctors.toArray
        | .recInfo v =>
          for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
        | _ => pure ()
    return (seen.size, axioms)
  let (rootCount, rootAxioms) ← walk #[root]
  let (allCount, allAxioms) ← walk owned
  logInfo m!"EXACT_CONDITIONAL_TYPE_AND_FROZEN_TARGET_PROVENANCE_PASS"
  logInfo m!"ROOT_CLOSURE_PASS CONSTANTS {rootCount} AXIOMS {rootAxioms}"
  logInfo m!"ALL_OWNED_PASS OWNED {owned.size} AUDIT_LOCAL {localOwned.size} CLOSURE {allCount} AXIOMS {allAxioms}"
  logInfo "HA0C_CONDITIONAL_ONLY; TWO_ANALYTIC_SUPPLIERS_OPEN; ORIGINAL_POINCARE_INCOMPLETE"
