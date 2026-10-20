import ProperRelativeAllCellAttachment
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`ProperNormalizedStrip, `ProperRegularNormalizedFamily,
    `ProperSpatialFamilyField, `ProperDeepSuspension, `ProperUpperTransport,
    `ProperRelativeAllCellAttachment]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let moduleNames := env.header.moduleNames
  let mut seen : Array Name := #[]
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if modules.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
            (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom or unsafe/partial/implementedBy declaration {n}"
        count := count + 1
        unless seen.contains m do seen := seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{axs}"
  unless modules.all seen.contains do throwError "Expected owned module missing"
  liftIO <| IO.println s!"COUNT\t{count}"

set_option pp.universes true in
#check @Poincare4D.ProperNativeCriticalAttachment.sigmaCompactSpace_of_proper_height
#print axioms Poincare4D.ProperNativeCriticalAttachment.sigmaCompactSpace_of_proper_height
set_option pp.universes true in
#check @Poincare4D.ProperNativeCriticalAttachment.normalizedFamily_compact_strip_of_proper
#print axioms Poincare4D.ProperNativeCriticalAttachment.normalizedFamily_compact_strip_of_proper
set_option pp.universes true in
#check @Poincare4D.ProperNativeCriticalAttachment.exists_proper_relative_all_cell_attachment
#print axioms Poincare4D.ProperNativeCriticalAttachment.exists_proper_relative_all_cell_attachment
