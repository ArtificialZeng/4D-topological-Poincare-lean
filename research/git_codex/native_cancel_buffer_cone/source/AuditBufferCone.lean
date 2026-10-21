import NativeCancelBufferCone
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000
set_option pp.proofs false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NativeCancelBufferCone]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if owned.contains mod then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration: {n}"
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{mod}\t{n}\t{axs}"
  if count == 0 then throwError "Empty coverage"
  liftIO <| IO.println s!"MODULE\tNativeCancelBufferCone\t{count}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

open Poincare4D.NativeRelativeCriticalSwap.CancelBufferCone in
#check @exists_canonical_buffer_cone
open Poincare4D.NativeRelativeCriticalSwap.CancelBufferCone in
#check @CanonicalBufferCone.rhoA_eq
open Poincare4D.NativeRelativeCriticalSwap.CancelBufferCone in
#check @CanonicalBufferCone.rhoB_eq
open Poincare4D.NativeRelativeCriticalSwap.CancelBufferCone in
#check @CanonicalBufferCone.arm_eq
open Poincare4D.NativeRelativeCriticalSwap.CancelBufferCone in
#check @CanonicalBufferCone.e₁_unit
open Poincare4D.NativeRelativeCriticalSwap.CancelBufferCone in
#check @CanonicalBufferCone.sigma_forward
open Poincare4D.NativeRelativeCriticalSwap.CancelBufferCone in
#check @CanonicalBufferCone.cone_consts
#print axioms Poincare4D.NativeRelativeCriticalSwap.CancelBufferCone.exists_canonical_buffer_cone
