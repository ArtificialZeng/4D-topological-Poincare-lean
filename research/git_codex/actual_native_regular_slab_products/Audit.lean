import ActualNativeSlabProductsSupplier
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualStaticSlabField, `ActualNativeSlabProductsSupplier]
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if owned.contains env.header.moduleNames[idx.toNat]! then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{n}\t{axs}"
  if count != 5 then throwError "Expected four public plus one generated actual native slab declarations, found {count}"
  liftIO <| IO.println s!"COUNT\t{count}"

set_option pp.universes true in
#check @Poincare4D.ActualNativeRegularSlabProducts.has_all_actual_native_regular_slab_products

set_option pp.universes true in
#check @Poincare4D.ActualNativeRegularSlabProducts.has_actual_native_regular_slab_product

#print axioms Poincare4D.ActualNativeRegularSlabProducts.exists_actual_native_regular_slab_field
#print axioms Poincare4D.ActualNativeRegularSlabProducts.has_all_actual_native_regular_slab_products
#print axioms Poincare4D.ActualNativeRegularSlabProducts.exists_actual_regular_transport
