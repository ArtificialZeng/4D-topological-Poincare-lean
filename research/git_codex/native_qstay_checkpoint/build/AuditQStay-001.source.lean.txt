import NativeQStayCheckpoint
import NativeQScaleTarget
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NativeQChartZ, `NativeQStayCheckpoint, `NativeQScaleTarget]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut counts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if owned.contains mod then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration: {n}"
        count := count + 1
        counts := counts.insert mod (counts.getD mod 0+1)
        liftIO <| IO.println s!"AUDIT\t{mod}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for mod in owned do
    let n := counts.getD mod 0
    if n==0 then throwError "Empty module coverage: {mod}"
    liftIO <| IO.println s!"MODULE\t{mod}\t{n}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"
  liftIO <| IO.println "CP1_ONLY_ALL_OWNED_SAFETY_PASS"

#check @Poincare4D.NativeRelativeCriticalSwap.NativeQStayCheckpoint.native_qstay_from_original
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeQStayCheckpoint.native_qstay_from_original
#check @Poincare4D.NativeRelativeCriticalSwap.NativeQChartZTargets.flow_segment_mem_qChartBall_of_raw
#check @Poincare4D.NativeRelativeCriticalSwap.NativeQScaleTargets.nativeQScaleTarget
