import OriginalNativeRelativeIndexOrdering
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeSlabInversions,`OriginalNativeRelativeIndexOrdering]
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
#check @Poincare4D.NativeRelativeIndexOrdering.slabInversions
#print axioms Poincare4D.NativeRelativeIndexOrdering.slabInversions


set_option pp.universes true in
#check @Poincare4D.NativeRelativeIndexOrdering.slabInversions_finite
#print axioms Poincare4D.NativeRelativeIndexOrdering.slabInversions_finite


set_option pp.universes true in
#check @Poincare4D.NativeRelativeIndexOrdering.exists_adjacent_native_inversion
#print axioms Poincare4D.NativeRelativeIndexOrdering.exists_adjacent_native_inversion


set_option pp.universes true in
#check @Poincare4D.NativeRelativeIndexOrdering.slabInversions_ssubset_of_native_swap
#print axioms Poincare4D.NativeRelativeIndexOrdering.slabInversions_ssubset_of_native_swap


set_option pp.universes true in
#check @Poincare4D.NativeRelativeIndexOrdering.native_selfIndexing_of_slabInversions_empty
#print axioms Poincare4D.NativeRelativeIndexOrdering.native_selfIndexing_of_slabInversions_empty


set_option pp.universes true in
#check @Poincare4D.NativeRelativeIndexOrdering.exists_original_native_ordering_of_inversion_count
#print axioms Poincare4D.NativeRelativeIndexOrdering.exists_original_native_ordering_of_inversion_count


set_option pp.universes true in
#check @Poincare4D.NativeRelativeIndexOrdering.exists_original_native_relative_index_ordering
#print axioms Poincare4D.NativeRelativeIndexOrdering.exists_original_native_relative_index_ordering
