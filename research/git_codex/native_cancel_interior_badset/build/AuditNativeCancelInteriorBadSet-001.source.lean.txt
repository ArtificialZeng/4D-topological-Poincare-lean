import NativeCancelInteriorBadSetConsumer
import Lean
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeCancelInteriorBadSet.nativeCancelInteriorBadSetTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeCancelInteriorBadSet.dfV_eq_neg_one_of_notMem_badSet
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeCancelInteriorBadSetConsumer.exact_raw_interior_bad_set
#print Poincare4D.NativeRelativeCriticalSwap.NativeCancelInteriorBadSetConsumer.exact_raw_interior_bad_set

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeCancelInteriorBadSetTarget,
    `NativeCancelInteriorBadSet, `NativeCancelInteriorBadSetConsumer]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n,ci) in env.constants.toList do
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
  let supplier := `Poincare4D.NativeRelativeCriticalSwap.NormalChartInterior.morseNormalChart_ball_interior
  let some idx := env.getModuleIdxFor? supplier | throwError "Native normal-chart interior supplier absent"
  unless env.header.moduleNames[idx.toNat]! == `NativeNormalChartInterior do
    throwError "Wrong native normal-chart interior source"
  liftIO <| IO.println "ACTUAL_NATIVE_NORMAL_CHART_INTERIOR_ORIGIN_PASS"
  liftIO <| IO.println s!"ALL_OWNED_STD3_SAFETY_PASS COUNT={total}"
  liftIO <| IO.println "EXACT_RAW_ACTUAL_INTERIOR_BADSET_PASS"
