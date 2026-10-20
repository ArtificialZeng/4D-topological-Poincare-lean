import ActualNativeHighHandleUnion
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let targets : Array Name := #[`ActualNativeHighHandleUnion]
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ←collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy {n}"
        if ci.isAxiom then throwError "Owned axiom {n}"
        count := count+1
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  if count<8 then throwError "Missing owned declarations"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ActualNativeHighHandlePi1.nativeAttaching
#check @Poincare4D.ActualNativeHighHandlePi1.continuous_nativeAttaching
#check @Poincare4D.ActualNativeHighHandlePi1.nativeCell_lower_meet
#check @Poincare4D.ActualNativeHighHandlePi1.nativeHandleUnionHomeomorph
#check @Poincare4D.ActualNativeHighHandlePi1.nativeHandleUnionHomeomorph_lower
#check @Poincare4D.ActualNativeHighHandlePi1.nativeHandleUnionHomeomorph_cell
#check @Poincare4D.ActualNativeHighHandlePi1.nativeUnionLower
#check @Poincare4D.ActualNativeHighHandlePi1.nativeUnionLower_point
#check @Poincare4D.ActualNativeHighHandlePi1.nativeUnionLower_pi1_bijective
#check @Poincare4D.ActualNativeHighHandlePi1.nativeUnionLowerPi1Equiv_toMonoidHom
#print axioms Poincare4D.ActualNativeHighHandlePi1.nativeHandleUnionHomeomorph
#print axioms Poincare4D.ActualNativeHighHandlePi1.nativeHandleUnionHomeomorph_lower
#print axioms Poincare4D.ActualNativeHighHandlePi1.nativeHandleUnionHomeomorph_cell
#print axioms Poincare4D.ActualNativeHighHandlePi1.nativeUnionLower_pi1_bijective
#print axioms Poincare4D.ActualNativeHighHandlePi1.nativeUnionLowerPi1Equiv_toMonoidHom
