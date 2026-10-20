import ActualNonzeroShift
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`LocalShiftShape, `LocalBumpShift, `CompactPerturbation, `NativeShiftMorseData, `ActualNativeCriticalValueShift, `ActualNonzeroShift]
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
#check @Poincare4D.ActualNativeCriticalValueShift.critical_add_const_iff
#print axioms Poincare4D.ActualNativeCriticalValueShift.critical_add_const_iff

set_option pp.universes true in
#check @Poincare4D.ActualNativeCriticalValueShift.hessian_add_const
#print axioms Poincare4D.ActualNativeCriticalValueShift.hessian_add_const

set_option pp.universes true in
#check @Poincare4D.ActualNativeCriticalValueShift.LocalShiftShape.critical_iff
#print axioms Poincare4D.ActualNativeCriticalValueShift.LocalShiftShape.critical_iff

set_option pp.universes true in
#check @Poincare4D.ActualNativeCriticalValueShift.LocalShiftShape.nondegenerate_iff
#print axioms Poincare4D.ActualNativeCriticalValueShift.LocalShiftShape.nondegenerate_iff

set_option pp.universes true in
#check @Poincare4D.ActualNativeCriticalValueShift.LocalShiftShape.index_eq
#print axioms Poincare4D.ActualNativeCriticalValueShift.LocalShiftShape.index_eq

set_option pp.universes true in
#check @Poincare4D.ActualNativeCriticalValueShift.morseStrip_of_localShiftShape
#print axioms Poincare4D.ActualNativeCriticalValueShift.morseStrip_of_localShiftShape

set_option pp.universes true in
#check @Poincare4D.ActualNativeCriticalValueShift.eventually_exists_local_bump_shift
#print axioms Poincare4D.ActualNativeCriticalValueShift.eventually_exists_local_bump_shift

set_option pp.universes true in
#check @Poincare4D.ActualNativeCriticalValueShift.proper_of_eqOn_compl_compact
#print axioms Poincare4D.ActualNativeCriticalValueShift.proper_of_eqOn_compl_compact

set_option pp.universes true in
#check @Poincare4D.ActualNativeCriticalValueShift.exists_isolating_neighborhood
#print axioms Poincare4D.ActualNativeCriticalValueShift.exists_isolating_neighborhood

set_option pp.universes true in
#check @Poincare4D.ActualNativeCriticalValueShift.interior_support_avoids_ends
#print axioms Poincare4D.ActualNativeCriticalValueShift.interior_support_avoids_ends

set_option pp.universes true in
#check @Poincare4D.ActualNativeCriticalValueShift.originalMorseDataOfLocalShift
#print axioms Poincare4D.ActualNativeCriticalValueShift.originalMorseDataOfLocalShift

set_option pp.universes true in
#check @Poincare4D.ActualNativeCriticalValueShift.eventually_exists_actual_critical_value_shift
#print axioms Poincare4D.ActualNativeCriticalValueShift.eventually_exists_actual_critical_value_shift

set_option pp.universes true in
#check @Poincare4D.ActualNativeCriticalValueShift.eventually_exists_actual_morse_strip_shift
#print axioms Poincare4D.ActualNativeCriticalValueShift.eventually_exists_actual_morse_strip_shift

set_option pp.universes true in
#check @Poincare4D.ActualNativeCriticalValueShift.exists_arbitrarily_small_nonzero_actual_shift
#print axioms Poincare4D.ActualNativeCriticalValueShift.exists_arbitrarily_small_nonzero_actual_shift
