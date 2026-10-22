import ProtectedMixedTripleConsumer
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let required : Array Name := #[`ProtectedMixedTripleTarget,`ProtectedMixedTripleFamily,`ProtectedMixedTripleBall,`ProtectedMixedTripleCore,`ProtectedMixedTripleConsumer]
  let owned := required ++ #[`AuditProtectedMixedTriple]
  let mut count := 0
  let mut privateCount := 0
  let mut internalCount := 0
  let mut counts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if owned.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy: {n}"
        count := count+1
        if isPrivateName n then privateCount := privateCount+1
        if n.isInternalDetail then internalCount := internalCount+1
        counts := counts.insert m (counts.getD m 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\tprivate={isPrivateName n}\tinternal={n.isInternalDetail}\t{axs}"
  for m in required do
    if counts.getD m 0 == 0 then throwError "Missing owned module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  liftIO <| IO.println s!"COUNT\t{count}\tPRIVATE\t{privateCount}\tINTERNAL\t{internalCount}"
  liftIO <| IO.println "ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"


open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let th ← Lean.Meta.inferType (mkConst ``Poincare4D.ActualProtectedMixedTripleExclusion.protectedMixedTripleExclusionTarget_holds)
    let raw := mkConst ``Poincare4D.ActualProtectedMixedTripleExclusion.protectedMixedTripleExclusionTarget
    unless ← Lean.Meta.isDefEq th raw do throwError "Core does not have exact frozen original type"
    let co ← Lean.Meta.inferType (mkConst ``Poincare4D.ActualProtectedMixedTripleExclusion.actual_protected_fixed_sphere_mixed_triple_exclusion)
    unless ← Lean.Meta.isDefEq co raw do throwError "Literal raw consumer type mismatch"
    logInfo "EXACT_FROZEN_RAW_CORE_AND_EXPANDED_CONSUMER_PASS"

#print axioms Poincare4D.ActualProtectedMixedTripleExclusion.actual_protected_fixed_sphere_mixed_triple_exclusion
