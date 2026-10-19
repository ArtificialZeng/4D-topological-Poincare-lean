import NativeEndHorizontalSeed
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`ProductEndHorizontalSeed, `NativeEndHorizontalSeed]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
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
  if count < 7 then throwError "Expected at least seven owned proof declarations, found {count}"
  liftIO <| IO.println s!"COUNT\t{count}"

set_option pp.universes true in
#check @Poincare4D.NativeEndHorizontalSeed.exists_product_end_horizontal_seed
set_option pp.universes true in
#check @Poincare4D.NativeEndHorizontalSeed.exists_bottom_joint_horizontal_seed
set_option pp.universes true in
#check @Poincare4D.NativeEndHorizontalSeed.exists_top_joint_horizontal_seed

#print axioms Poincare4D.NativeEndHorizontalSeed.exists_bottom_joint_horizontal_seed
#print axioms Poincare4D.NativeEndHorizontalSeed.exists_top_joint_horizontal_seed
