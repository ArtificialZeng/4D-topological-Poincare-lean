import RetainedSignScalar
import OriginalRetainedParameterLoci
import ActualRetainedComplementIntervals
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`RetainedSignScalar, `OriginalRetainedParameterLoci,
    `ActualRetainedComplementIntervals]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy {n}"
        if ci.isAxiom then throwError "Owned axiom {n}"
        count := count+1
        counts := counts.insert moduleName (counts.getD moduleName 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let n := counts.getD moduleName 0
    if n == 0 then throwError "No declarations audited in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{n}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#print axioms Poincare4D.ActualRetainedComplementIntervals.exists_retained_sign_scalar
#print axioms Poincare4D.ActualRetainedComplementIntervals.finite_retained_complement_intervals
#print axioms Poincare4D.ActualRetainedComplementIntervals.original_deleted_raw_tail_isClosed
#print axioms Poincare4D.ActualRetainedComplementIntervals.original_curve_retained_parameter_data
#print axioms Poincare4D.ActualRetainedComplementIntervals.exists_bottom_retained_complement_intervals
#print axioms Poincare4D.ActualRetainedComplementIntervals.exists_top_retained_complement_intervals
#check @Poincare4D.ActualRetainedComplementIntervals.exists_bottom_retained_complement_intervals
#check @Poincare4D.ActualRetainedComplementIntervals.exists_top_retained_complement_intervals
