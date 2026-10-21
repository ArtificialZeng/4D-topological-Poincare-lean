import NativeCanonicalFieldPackage
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut hasProof := false
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx.toNat]! == `NativeCanonicalFieldPackage then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Invalid owned declaration: {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{axs}"
        count := count+1
        if n == `Poincare4D.NativeRelativeCriticalSwap.CanonicalFieldPackage.exists_native_canonical_field then
          hasProof := true
  unless hasProof do throwError "Missing actual canonical-field existence theorem"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "CANONICAL_ACTUAL_FIELD_NO_SLAB_INPUT_STD3_SAFETY_PASS"

#check @Poincare4D.NativeRelativeCriticalSwap.CanonicalFieldPackage.exists_native_canonical_field
#print axioms Poincare4D.NativeRelativeCriticalSwap.CanonicalFieldPackage.exists_native_canonical_field
