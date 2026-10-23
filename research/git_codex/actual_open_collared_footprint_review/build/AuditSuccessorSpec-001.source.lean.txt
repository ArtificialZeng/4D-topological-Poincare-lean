import CollaredHandleSquareRefines
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalCollaredHandleSquareTarget, `CollaredHandleSquareRefines, `AuditSuccessorSpec]
  let mut count := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditSuccessorSpec
    if owned.contains moduleName then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axiom dependency for {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Disallowed declaration: {n}"
      count := count + 1
      liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless count ≥ 2 do throwError "Missing successor definition or conditional refinement"
  liftIO <| IO.println s!"ALL\t{count}"
  liftIO <| IO.println "SUCCESSOR_SPEC_ONLY_AND_CONDITIONAL_REFINEMENT_STD3_SAFETY_PASS"
