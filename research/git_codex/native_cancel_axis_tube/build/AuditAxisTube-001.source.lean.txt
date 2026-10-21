import NativeCancelAxisCone
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NativeCancelAxisTube, `NativeAxisConeGeometry, `NativeCancelAxisCone]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if owned.contains mod then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration: {n}"
        counts := counts.insert mod (counts.getD mod 0 + 1)
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{mod}\t{n}\t{axs}"
  for mod in owned do
    let c := counts.getD mod 0
    if c == 0 then throwError "Empty coverage {mod}"
    liftIO <| IO.println s!"MODULE\t{mod}\t{c}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

open Poincare4D.NativeRelativeCriticalSwap.CancelAxisTube in
#check @AxisData.pi_axis
open Poincare4D.NativeRelativeCriticalSwap.CancelAxisTube in
#check @AxisData.axis_mem_tube
open Poincare4D.NativeRelativeCriticalSwap.CancelAxisTube in
#check @AxisData.zeta_axis
open Poincare4D.NativeRelativeCriticalSwap.CancelAxisTube in
#check @compact_axis_cone
open Poincare4D.NativeRelativeCriticalSwap.CancelAxisTube in
#check @AxisData.exists_cone_control
#print axioms Poincare4D.NativeRelativeCriticalSwap.CancelAxisTube.AxisData.pi_axis
#print axioms Poincare4D.NativeRelativeCriticalSwap.CancelAxisTube.AxisData.exists_cone_control
