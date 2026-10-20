import FiniteStrictHalfhandleInterior
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`StrictFootInterior, `FreeStrictInterior, `ActualStrictHalfhandleInterior, `FiniteStrictHalfhandleInterior]
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in constants do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#print axioms Poincare4D.ActualStrictHalfhandleInterior.strict_box_mem_interior_adjoining
#print axioms Poincare4D.ActualStrictHalfhandleInterior.free_whole_mem_interior
#print axioms Poincare4D.ActualStrictHalfhandleInterior.Bottom.foot_mem_interior
#print axioms Poincare4D.ActualStrictHalfhandleInterior.Top.foot_mem_interior
#print axioms Poincare4D.ActualStrictHalfhandleInterior.Bottom.strict_mem_interior
#print axioms Poincare4D.ActualStrictHalfhandleInterior.Top.strict_mem_interior
#print axioms Poincare4D.ActualStrictHalfhandleInterior.bottom_mem_interior_Aplus
#print axioms Poincare4D.ActualStrictHalfhandleInterior.top_mem_interior_Aplus
#print axioms Poincare4D.ActualStrictHalfhandleInterior.bottom_frontier_normal_or_roof
#print axioms Poincare4D.ActualStrictHalfhandleInterior.top_frontier_normal_or_roof
