import LinearBundleConsumer
import Lean
#print axioms Poincare4D.CompactContractibleLinearBundle.compactContractibleLinearTarget_holds
#print axioms Poincare4D.CompactContractibleLinearBundle.exact_original_vector_bundle_consumer
open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let owned : Array Name := #[`LinearBundleTarget,`LinearStrip,`LinearCoveringHomotopy,`LinearBundleIso,`CompactContractibleLinear,`LinearBundleConsumer]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mn := env.header.moduleNames[idx.toNat]!
      if owned.contains mn then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy {n}"
        let axs ←collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstd3 {n}: {axs}"
        counts := counts.insert mn (counts.getD mn 0+1)
        total := total+1
        liftIO <| IO.println s!"AUDIT\t{n}\t{mn}\tprivate={isPrivateName n}\tgenerated={n.isInternalDetail}\t{axs}"
  for mn in owned do
    unless counts.getD mn 0>0 do throwError "No owned declarations in {mn}"
    liftIO <| IO.println s!"MODULE\t{mn}\t{counts.getD mn 0}"
  liftIO <| IO.println s!"ALL_OWNED_STD3_SAFETY_PASS COUNT={total}"
