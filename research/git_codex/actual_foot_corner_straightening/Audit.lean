import LocalActualUnionShape
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualFootUnion, `FiniteConcaveStraightening,
    `ActualActiveFootConstraints, `LocalActualUnionShape]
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

#check @Poincare4D.ActualFootCornerStraightening.Bottom.exists_adjoining_union_chart
#check @Poincare4D.ActualFootCornerStraightening.Top.exists_adjoining_union_chart
#check @Poincare4D.ActualFootCornerStraightening.FiniteConcave.homeomorph
#check @Poincare4D.ActualFootCornerStraightening.FiniteConcave.halfspace_iff
#check @Poincare4D.ActualFootCornerStraightening.ActiveFoot.active_slot_injective
#check @Poincare4D.ActualFootCornerStraightening.Bottom.exists_actual_active_union_chart
#check @Poincare4D.ActualFootCornerStraightening.Top.exists_actual_active_union_chart
#print axioms Poincare4D.ActualFootCornerStraightening.Bottom.exists_actual_active_union_chart
#print axioms Poincare4D.ActualFootCornerStraightening.Top.exists_actual_active_union_chart
#print axioms Poincare4D.ActualFootCornerStraightening.FiniteConcave.homeomorph
#print axioms Poincare4D.ActualFootCornerStraightening.FiniteConcave.halfspace_iff
