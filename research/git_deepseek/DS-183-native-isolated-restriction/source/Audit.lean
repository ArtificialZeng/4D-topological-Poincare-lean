import NativeIsolatedRestriction
import Lean

set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`DS183IsolatedRestrictionTarget, `NativeIsolatedRestriction]
  let nsPrefix := "Poincare4D.NativeRelativeCriticalSwap.IsolatedRestrictionTargets."
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut nsCounts : Std.HashMap Name Nat := {}
  let mut privateCounts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut hasTarget := false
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
          nsCounts := nsCounts.insert moduleName (nsCounts.getD moduleName 0 + 1)
        else if !isPrivateName n then
          throwError "Owned-module declaration outside the owned namespace: {n}"
        else
          privateCounts := privateCounts.insert moduleName (privateCounts.getD moduleName 0 + 1)
        if n == `Poincare4D.NativeRelativeCriticalSwap.IsolatedRestrictionTargets.nativeIsolatedRestrictionTarget then
          hasTarget := true
        if n == `Poincare4D.NativeRelativeCriticalSwap.IsolatedRestrictionTargets.nativeIsolatedRestrictionTarget_proof then
          hasTargetProof := true
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless hasTarget do throwError "Missing owned exact target nativeIsolatedRestrictionTarget"
  unless hasTargetProof do throwError "Missing owned exact-target theorem nativeIsolatedRestrictionTarget_proof"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    if nsCounts.getD moduleName 0 + privateCounts.getD moduleName 0 != moduleCount then
      throwError "Namespaced/orphan declaration mismatch in {moduleName}: \
        ns={nsCounts.getD moduleName 0} private={privateCounts.getD moduleName 0} total={moduleCount}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#check @Poincare4D.NativeRelativeCriticalSwap.IsolatedRestrictionTargets.nativeIsolatedRestrictionTarget
#check Poincare4D.NativeRelativeCriticalSwap.IsolatedRestrictionTargets.nativeIsolatedRestrictionTarget_proof
#print axioms Poincare4D.NativeRelativeCriticalSwap.IsolatedRestrictionTargets.nativeIsolatedRestrictionTarget_proof
