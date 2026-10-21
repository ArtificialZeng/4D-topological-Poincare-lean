import NativeStripRestriction
import Lean

set_option pp.maxSteps 100000
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeStripRestriction]
  let nsPrefix := "Poincare4D.NativeRelativeCriticalSwap.NextIsolationTargets."
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut nsCount : Nat := 0
  let mut privateCount : Nat := 0
  let mut count : Nat := 0
  let mut hasProducer := false
  let mut hasTargetProof := false
  for (n, ci) in constants do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if n.toString.startsWith nsPrefix then
          nsCount := nsCount + 1
        else if !isPrivateName n then
          throwError "Owned-module declaration outside the owned namespace: {n}"
        else
          privateCount := privateCount + 1
        if n == `Poincare4D.NativeRelativeCriticalSwap.NextIsolationTargets.exists_native_restrict then
          hasProducer := true
        if n == `Poincare4D.NativeRelativeCriticalSwap.NextIsolationTargets.nativeRestrictionTarget_proof then
          hasTargetProof := true
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless hasProducer do throwError "Missing owned producer exists_native_restrict"
  unless hasTargetProof do throwError "Missing owned exact-target theorem nativeRestrictionTarget_proof"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    if nsCount + privateCount != moduleCount then
      throwError "Namespaced/orphan declaration mismatch in {moduleName}: ns={nsCount} private={privateCount} total={moduleCount}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#check @Poincare4D.NativeRelativeCriticalSwap.NextIsolationTargets.nativeRestrictionTarget
#check @Poincare4D.NativeRelativeCriticalSwap.NextIsolationTargets.exists_native_restrict
#check @Poincare4D.NativeRelativeCriticalSwap.NextIsolationTargets.nativeRestrictionTarget_proof
#print axioms Poincare4D.NativeRelativeCriticalSwap.NextIsolationTargets.exists_native_restrict
#print axioms Poincare4D.NativeRelativeCriticalSwap.NextIsolationTargets.nativeRestrictionTarget_proof
