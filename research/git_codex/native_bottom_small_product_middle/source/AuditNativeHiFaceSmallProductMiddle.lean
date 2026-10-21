import NativeHiFaceSmallProductMiddleConsumer
import Lean
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeHiFaceSmallProductMiddle.nativeHiFaceSmallProductMiddle_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeHiFaceSmallProductMiddleConsumer.exact_raw_small_product_middle
#print Poincare4D.NativeRelativeCriticalSwap.NativeHiFaceSmallProductMiddleConsumer.exact_raw_small_product_middle

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeHiFaceSmallProductMiddleTarget,
    `NativeHiFaceSmallProductMiddle, `NativeHiFaceSmallProductMiddleConsumer]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mn := env.header.moduleNames[idx.toNat]!
      if owned.contains mn then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy: {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstd3 for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        counts := counts.insert mn (counts.getD mn 0+1)
        total := total+1
  for mn in owned do
    unless counts.getD mn 0>0 do throwError "Empty owned module {mn}"
    liftIO <| IO.println s!"MODULE\t{mn}\t{counts.getD mn 0}"
  for (supplier, origin) in [
    (`Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceCore.hi₁_face, `NativeQPositiveFaceCore),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceCore.qNormProductSq_eq_ζ, `NativeQPositiveFaceCore),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube, `NativeMiddleCarrierCharacterization),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeQHiFaceSign.nativeQHiFaceSignTarget_proof, `NativeQHiFaceSign)] do
    let some idx := env.getModuleIdxFor? supplier | throwError "Supplier absent {supplier}"
    unless env.header.moduleNames[idx.toNat]! == origin do throwError "Wrong supplier module {supplier}"
    let axs ← collectAxioms supplier
    unless axs.all allowed.contains do throwError "Supplier nonstd3 {supplier}: {axs}"
    liftIO <| IO.println s!"SUPPLIER_ORIGIN_STD3_PASS {supplier}"
  liftIO <| IO.println s!"ALL_OWNED_STD3_SAFETY_PASS COUNT={total}"
  liftIO <| IO.println "EXACT_RAW_UNCONDITIONAL_SMALL_PRODUCT_MIDDLE_PASS"
