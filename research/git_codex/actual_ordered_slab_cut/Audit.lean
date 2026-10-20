import OrderedCutLevelAtlas
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`FiniteIndexCut,`OriginalOrderedSlabCut,`OrderedCutResident,`OrderedCutLevelAtlas]
  -- Memoize the header projection: its getter maps over ALL module data.
  -- Recomputing it for every declaration made the first gate CPU-bound.
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in constants do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"

set_option pp.universes true in
#check @Poincare4D.ActualOrderedSlabCut.exists_native_index_two_three_cut
#print axioms Poincare4D.ActualOrderedSlabCut.exists_native_index_two_three_cut


set_option pp.universes true in
#check @Poincare4D.ActualOrderedSlabCut.exists_original_ordered_slab_cut
#print axioms Poincare4D.ActualOrderedSlabCut.exists_original_ordered_slab_cut


set_option pp.universes true in
#check @Poincare4D.ActualOrderedSlabCut.full_level_nonempty_of_joined_brackets
#print axioms Poincare4D.ActualOrderedSlabCut.full_level_nonempty_of_joined_brackets


set_option pp.universes true in
#check @Poincare4D.ActualOrderedSlabCut.ordered_cut_resident_of_original_critical_brackets
#print axioms Poincare4D.ActualOrderedSlabCut.ordered_cut_resident_of_original_critical_brackets


set_option pp.universes true in
#check @Poincare4D.ActualOrderedSlabCut.regularCutChartedSpace
#print axioms Poincare4D.ActualOrderedSlabCut.regularCutChartedSpace


set_option pp.universes true in
#check @Poincare4D.ActualOrderedSlabCut.actual_cut_compactSpace
#print axioms Poincare4D.ActualOrderedSlabCut.actual_cut_compactSpace


set_option pp.universes true in
#check @Poincare4D.ActualOrderedSlabCut.regular_cut_level_geometry
#print axioms Poincare4D.ActualOrderedSlabCut.regular_cut_level_geometry


set_option pp.universes true in
#check @Poincare4D.ActualOrderedSlabCut.exists_original_ordered_slab_smooth_cut
#print axioms Poincare4D.ActualOrderedSlabCut.exists_original_ordered_slab_smooth_cut
