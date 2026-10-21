import NativeCanonicalMiddleParameters
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000
set_option pp.proofs false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NativeCanonicalCancelConsts, `NativeCanonicalMiddleParameters]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  for mod in owned do
    let mut count := 0
    for (n,ci) in env.constants.toList do
      if let some idx := env.getModuleIdxFor? n then
        if env.header.moduleNames[idx.toNat]! == mod then
          let axs ← collectAxioms n
          unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
          if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
            throwError "Forbidden owned declaration: {n}"
          count := count + 1
          liftIO <| IO.println s!"AUDIT\t{mod}\t{n}\t{axs}"
    if count == 0 then throwError "Empty coverage: {mod}"
    total := total + count
    liftIO <| IO.println s!"MODULE\t{mod}\t{count}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println s!"STD3\t{allowed}"

open Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts in
#check @CanonicalFullCancelConsts
open Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts in
#check @CanonicalFullCancelConsts.consts
open Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts in
#check @exists_canonical_full_cancel_consts
open Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts in
#check @CanonicalFullCancelConsts.middleParameters
open Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts in
#check @CanonicalFullCancelConsts.middleParameters_values
open Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts in
#check @CanonicalFullCancelConsts.middleParameters_nu_sub_eta_pos
open Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts in
#check @CanonicalFullCancelConsts.middleParameters_lam_bound
open Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts in
#check @CanonicalFullCancelConsts.middleParameters_lam_pos
open Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts in
#check @exists_canonical_full_cancel_parameters
#print axioms Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts.exists_canonical_full_cancel_consts
#print axioms Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts.CanonicalFullCancelConsts.middleParameters
#print axioms Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts.exists_canonical_full_cancel_parameters
