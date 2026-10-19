import NativeRegionContainment
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx.toNat]! == `NativeRegionContainment then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{n}\t{axs}"
  if count == 0 then throwError "No owned declarations found"
  liftIO <| IO.println s!"COUNT\t{count}"
#check @Poincare4D.ActualNativeRegionContainment.nativeEndRegions_pairwise_disjoint
#print axioms Poincare4D.ActualNativeRegionContainment.nativeEndRegions_pairwise_disjoint
#print axioms Poincare4D.ActualNativeRegionContainment.end_kernel_subset_nativeEndRegion
#print axioms Poincare4D.ActualNativeRegionContainment.nativeEndRegion_isClosed
