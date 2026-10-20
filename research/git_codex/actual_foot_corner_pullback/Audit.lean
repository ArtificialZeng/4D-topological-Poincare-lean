import PhysicalFootCornerAdapter
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeClockInterior, `NativeClockBoundary, `FootChartPullback,
    `RealActiveCornerParameters, `BoundaryActiveCornerParameters, `ActualCornerChartConsumer,
    `ActualFootCornerPullback, `PhysicalFootCornerAdapter]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := env.header.moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Nonstandard transitive axioms for {n}: {axs}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        count := count+1
        counts := counts.insert moduleName (counts.getD moduleName 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for m in owned do
    let c := counts.getD m 0
    if c==0 then throwError "Empty owned module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{c}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"


#check @Poincare4D.ActualFootCornerPullback.clockInterior
#check @Poincare4D.ActualFootCornerPullback.clockBoundary
#check @Poincare4D.ActualFootCornerPullback.throughFoot_membership
#check @Poincare4D.ActualFootCornerPullback.interiorParameters_halfspace
#check @Poincare4D.ActualFootCornerPullback.boundaryParameters_halfspace
#check @Poincare4D.ActualFootCornerPullback.boundaryParameters_clock
#check @Poincare4D.ActualFootCornerPullback.exists_interior_halfspace_chart
#check @Poincare4D.ActualFootCornerPullback.exists_physical_zero_corner_chart
#check @Poincare4D.ActualFootCornerPullback.Bottom.exists_actual_corner_charts
#check @Poincare4D.ActualFootCornerPullback.Top.exists_actual_corner_charts
#check @Poincare4D.ActualFootCornerPullback.Bottom.exists_physical_corner_charts
#check @Poincare4D.ActualFootCornerPullback.Top.exists_physical_corner_charts
#print axioms Poincare4D.ActualFootCornerPullback.clockInterior
#print axioms Poincare4D.ActualFootCornerPullback.clockBoundary
#print axioms Poincare4D.ActualFootCornerPullback.throughFoot_membership
#print axioms Poincare4D.ActualFootCornerPullback.interiorParameters_halfspace
#print axioms Poincare4D.ActualFootCornerPullback.boundaryParameters_halfspace
#print axioms Poincare4D.ActualFootCornerPullback.boundaryParameters_clock
#print axioms Poincare4D.ActualFootCornerPullback.exists_interior_halfspace_chart
#print axioms Poincare4D.ActualFootCornerPullback.exists_physical_zero_corner_chart
#print axioms Poincare4D.ActualFootCornerPullback.Bottom.exists_actual_corner_charts
#print axioms Poincare4D.ActualFootCornerPullback.Top.exists_actual_corner_charts
#print axioms Poincare4D.ActualFootCornerPullback.Bottom.exists_physical_corner_charts
#print axioms Poincare4D.ActualFootCornerPullback.Top.exists_physical_corner_charts
