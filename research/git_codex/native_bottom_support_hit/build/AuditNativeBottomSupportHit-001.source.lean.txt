import NativeBottomSupportHit
import Lean

#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeBottomSupportHit.p_mem_interior_carrier
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeBottomSupportHit.q_mem_interior_carrier
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeBottomSupportHit.nativeHitCarrierOrBottom_holds
#print Poincare4D.NativeRelativeCriticalSwap.NativeBottomSupportHit.nativeHitCarrierOrBottom_holds

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeBottomSupportHitTarget,`NativeBottomSupportGeometry,`NativeBottomSupportHit]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mn := env.header.moduleNames[idx.toNat]!
      if owned.contains mn then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy: {n}"
        let axs ←collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstd3 for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        counts := counts.insert mn (counts.getD mn 0+1)
        total := total+1
  for mn in owned do
    unless counts.getD mn 0>0 do throwError "Empty owned module {mn}"
    liftIO <| IO.println s!"MODULE\t{mn}\t{counts.getD mn 0}"
  liftIO <| IO.println s!"ALL_OWNED_STD3_SAFETY_PASS COUNT={total}"
