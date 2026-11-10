import TriadRegularizationR2
import ProductCollarComparisonR2
import Lean

/-! Safety/type audit for PARTIAL R2 fragments. It certifies no full instance. -/
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let ci ← getConstInfo `Poincare4D.CompactTriadInterfaceR2.compactStageComparisonTargetR2_holds
    unless ← Meta.isDefEq ci.type
      (mkConst `Poincare4D.CompactTriadInterfaceR2.compactStageComparisonTargetR2) do
      throwError "Not the frozen PARTIAL provenance target"
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TriadRegularizationTargetR2, `TriadRegularizationR2,
    `ProductCollarComparisonR2]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if owned.contains m || m == env.mainModule then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy: {n}"
      if ci.isAxiom then throwError "Owned axiom: {n}"
      total := total + 1
      counts := counts.insert m (counts.getD m 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{axs}"
  for m in owned do
    if counts.getD m 0 == 0 then throwError "Missing audited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  if (env.getProjectionFnInfo?
      `Poincare4D.CompactTriadInterfaceR2.CanonicalSphereRecordR2.boundary).isSome then
    throwError "Canonical boundary became a mutable projection"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "EXACT_PARTIAL_FROZEN_TYPE_PASS; NO_FULL_R2_INSTANCE; ORIGINAL_THEOREM_INCOMPLETE"

#print axioms Poincare4D.CompactTriadInterfaceR2.compactStageComparisonTargetR2_holds
#print axioms Poincare4D.CompactTriadInterfaceR2.originalBand_compactR2
#print axioms Poincare4D.CompactTriadInterfaceR2.corner_requires_transportR2
#print axioms Poincare4D.CompactTriadInterfaceR2.collarTest_moves_upperR2
