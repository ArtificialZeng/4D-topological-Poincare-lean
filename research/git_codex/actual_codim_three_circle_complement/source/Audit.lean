import ActualOriginalHighLevelResidents
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[ `ActualOriginalHighLevelResidents ]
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

set_option pp.piBinderTypes true
#check @Poincare4D.ActualOriginalLevelResidents.original_function_unbounded_above
#print axioms Poincare4D.ActualOriginalLevelResidents.original_function_unbounded_above
#check @Poincare4D.ActualOriginalLevelResidents.original_full_level_nonempty_of_le
#print axioms Poincare4D.ActualOriginalLevelResidents.original_full_level_nonempty_of_le
#check @Poincare4D.ActualOriginalLevelResidents.originalTopSeed
#print axioms Poincare4D.ActualOriginalLevelResidents.originalTopSeed
#check @Poincare4D.ActualOriginalLevelResidents.original_high_full_levels_nonempty
#print axioms Poincare4D.ActualOriginalLevelResidents.original_high_full_levels_nonempty
#check @Poincare4D.ActualOriginalLevelResidents.sorted_full_level_nonempty_of_original_top_seed
#print axioms Poincare4D.ActualOriginalLevelResidents.sorted_full_level_nonempty_of_original_top_seed
