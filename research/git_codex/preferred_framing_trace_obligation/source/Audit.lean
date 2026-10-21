import ActualDetectorSeam
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualPuncturedBoundary, `ActualOutsideDetector,
    `ActualLocalDetector, `ActualDetectorSeam]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration: {n}"
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{axs}"
  for m in owned do
    let c := counts.getD m 0
    if c == 0 then throwError "Empty coverage: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{c}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

open Poincare4D.PreferredFramingTraceObligation in
#check @longitudeLoop
open Poincare4D.PreferredFramingTraceObligation in
#check @meridianLoop
open Poincare4D.PreferredFramingTraceObligation in
#check @outsideDetector
open Poincare4D.PreferredFramingTraceObligation in
#check @localDetector
open Poincare4D.PreferredFramingTraceObligation in
#check @actual_port_seam
open Poincare4D.PreferredFramingTraceObligation in
#check @ActualDetectorPortCompatibility
open Poincare4D.PreferredFramingTraceObligation in
#check @ActualWholeDetectorQuestion

#print axioms Poincare4D.PreferredFramingTraceObligation.outerBoundary_mem_core_iff
#print axioms Poincare4D.PreferredFramingTraceObligation.outside_normal_ne_zero
#print axioms Poincare4D.PreferredFramingTraceObligation.bridgeValue_ne_zero
#print axioms Poincare4D.PreferredFramingTraceObligation.actual_port_seam
