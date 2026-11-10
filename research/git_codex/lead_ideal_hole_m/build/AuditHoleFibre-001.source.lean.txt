import HoleFibreObstruction
import IdealStepThreeTarget
import Lean

/-! Audit of the partial M1 results and the diagnostic only. This is not the
M4 gate AuditIdealHoleM and does not assert idealHoleMTarget. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`HoleFibreFormula, `HoleFibreObstruction]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let ownedNames : Array Name := Id.run do
    let mut acc : Array Name := #[]
    for i in [0:env.header.moduleNames.size] do
      if owned.contains env.header.moduleNames[i]! then
        acc := acc ++ env.header.moduleData[i]!.constNames
    return acc
  if ownedNames.isEmpty then throwError "Owned enumeration is empty"
  for n in ownedNames do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do
      throwError "Nonstandard axioms for {n}: {axs}"
  for n in #[`Poincare4D.IdealDesign.HoleFibre.FF_arcI_collar,
      `Poincare4D.IdealDesign.HoleFibre.FF_arcIII_collar,
      `Poincare4D.IdealDesign.HoleFibre.FF_hookA_collar,
      `Poincare4D.IdealDesign.HoleFibre.FF_hookB_collar,
      `Poincare4D.IdealDesign.HoleFibre.hookA_collar_strip_failure,
      `Poincare4D.IdealDesign.HoleFibre.not_unrestricted_FF_hookA] do
    unless ownedNames.contains n do throwError "Missing audited result {n}"
  let frozen := `Poincare4D.IdealDesign.idealHoleMTarget
  let some idx := env.getModuleIdxFor? frozen | throwError "Missing frozen target"
  unless env.header.moduleNames[idx.toNat]! == `IdealStepThreeTarget do
    throwError "Frozen target module changed"
  liftIO <| IO.println s!"OWNED_CONSTANTS\t{ownedNames.size}"
  liftIO <| IO.println "PARTIAL_M1_AND_DIAGNOSTIC_OWNED_STD3_PASS"
