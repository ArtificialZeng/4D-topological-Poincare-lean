import ActualMorseHeightTranslation
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualMorseHeightTranslation]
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
#check @Poincare4D.MorseHeightTranslation.nondegenerate_add_const_iff
#print axioms Poincare4D.MorseHeightTranslation.nondegenerate_add_const_iff

set_option pp.universes true in
#check @Poincare4D.MorseHeightTranslation.originalMorseDataAddConst
#print axioms Poincare4D.MorseHeightTranslation.originalMorseDataAddConst

set_option pp.universes true in
#check @Poincare4D.MorseHeightTranslation.originalMorseDataAddConst_neighborhoods
#print axioms Poincare4D.MorseHeightTranslation.originalMorseDataAddConst_neighborhoods

set_option pp.universes true in
#check @Poincare4D.MorseHeightTranslation.originalMorseDataAddConst_critical_iff
#print axioms Poincare4D.MorseHeightTranslation.originalMorseDataAddConst_critical_iff

set_option pp.universes true in
#check @Poincare4D.MorseHeightTranslation.originalMorseDataAddConst_index
#print axioms Poincare4D.MorseHeightTranslation.originalMorseDataAddConst_index

set_option pp.universes true in
#check @Poincare4D.MorseHeightTranslation.originalMorseDataAddConst_critical_values_injective
#print axioms Poincare4D.MorseHeightTranslation.originalMorseDataAddConst_critical_values_injective

set_option pp.universes true in
#check @Poincare4D.MorseHeightTranslation.originalMorseDataAddConst_bottom
#print axioms Poincare4D.MorseHeightTranslation.originalMorseDataAddConst_bottom

set_option pp.universes true in
#check @Poincare4D.MorseHeightTranslation.originalMorseDataAddConst_top
#print axioms Poincare4D.MorseHeightTranslation.originalMorseDataAddConst_top

set_option pp.universes true in
#check @Poincare4D.MorseHeightTranslation.sublevel_add_const
#print axioms Poincare4D.MorseHeightTranslation.sublevel_add_const

set_option pp.universes true in
#check @Poincare4D.MorseHeightTranslation.level_add_const
#print axioms Poincare4D.MorseHeightTranslation.level_add_const

set_option pp.universes true in
#check @Poincare4D.MorseHeightTranslation.normalized_height_bounded_below
#print axioms Poincare4D.MorseHeightTranslation.normalized_height_bounded_below
