import NativeInteriorRegularity
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`InteriorChartTransport, `OriginalInteriorRegularity, `NativeInteriorRegularity]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe or implementation override for {n}"
        if ci.isAxiom then
          throwError "Owned axiom declaration {n}"
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs}"
  if count != 9 then
    throwError "Expected nine owned declarations, found {count}"
  liftIO <| IO.println s!"COUNT\t{count}"

set_option pp.universes true in
#check @Poincare4D.ActualInteriorCorrectionRegularity.original_family_mfderiv_ne_zero
set_option pp.universes true in
#check @Poincare4D.ActualInteriorCorrectionRegularity.add_interiorCorrection_mfderiv_ne_zero
set_option pp.universes true in
#check @Poincare4D.ActualInteriorCorrectionRegularity.actual_interior_corrected_noncritical

#print axioms Poincare4D.ActualInteriorCorrectionRegularity.original_family_mfderiv_ne_zero
#print axioms Poincare4D.ActualInteriorCorrectionRegularity.add_interiorCorrection_mfderiv_ne_zero
#print axioms Poincare4D.ActualInteriorCorrectionRegularity.actual_interior_corrected_noncritical
