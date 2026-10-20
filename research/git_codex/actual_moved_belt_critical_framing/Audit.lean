import OriginalMovedBeltCriticalFraming
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`MovedBeltSourceFrame,`ActualMovedBeltCriticalFraming,`OriginalMovedBeltCriticalFraming]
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


#check @Poincare4D.ActualMovedBeltCriticalFraming.movedBeltAtNext_smooth
#print axioms Poincare4D.ActualMovedBeltCriticalFraming.movedBeltAtNext_smooth


#check @Poincare4D.ActualMovedBeltCriticalFraming.movedBeltAtNext_closedEmbedding
#print axioms Poincare4D.ActualMovedBeltCriticalFraming.movedBeltAtNext_closedEmbedding


#check @Poincare4D.ActualMovedBeltCriticalFraming.movedBeltAtNext_frame
#print axioms Poincare4D.ActualMovedBeltCriticalFraming.movedBeltAtNext_frame


#check @Poincare4D.ActualMovedBeltCriticalFraming.framed_sphere_image_between_opens
#print axioms Poincare4D.ActualMovedBeltCriticalFraming.framed_sphere_image_between_opens


#check @Poincare4D.ActualMovedBeltCriticalFraming.CanonicalMovedBeltFraming
#print axioms Poincare4D.ActualMovedBeltCriticalFraming.CanonicalMovedBeltFraming


#check @Poincare4D.ActualMovedBeltCriticalFraming.canonicalMovedBeltFraming_of_avoidance
#print axioms Poincare4D.ActualMovedBeltCriticalFraming.canonicalMovedBeltFraming_of_avoidance


#check @Poincare4D.ActualMovedBeltCriticalFraming.upper_native_regular_of_only
#print axioms Poincare4D.ActualMovedBeltCriticalFraming.upper_native_regular_of_only


#check @Poincare4D.ActualMovedBeltCriticalFraming.exists_actual_moved_belt_critical_framing
#print axioms Poincare4D.ActualMovedBeltCriticalFraming.exists_actual_moved_belt_critical_framing


#check @Poincare4D.ActualMovedBeltCriticalFraming.exists_original_moved_belt_critical_framing
#print axioms Poincare4D.ActualMovedBeltCriticalFraming.exists_original_moved_belt_critical_framing
