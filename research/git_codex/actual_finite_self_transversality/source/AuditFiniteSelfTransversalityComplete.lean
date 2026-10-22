import ContinuousSelfTransversalityConsumer
import Lean

/-! All-owned declaration provenance census includes private and generated
constants. Every transitive axiom is one of the standard three, and owned
axioms, unsafe/partial definitions and implemented-by substitutions are rejected. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`FiniteSelfTransversalityTarget, `OriginalPairPacket,
    `OriginalMasterBall, `ResidualTransversality, `FiniteTransverseChoice,
    `MasterRelativeReplacement, `FiniteSelfTransversalityFinal, `FiniteSelfTransversalityConsumer,
    `ContinuousSelfTransversalityTarget, `ContinuousSelfTransversality,
    `ContinuousSelfTransversalityConsumer]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  let mut counts : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := env.header.moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Nonstandard dependency {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
            (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration {n}"
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        total := total + 1
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let count := counts.getD moduleName 0
    if count == 0 then throwError "Empty owned module {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{count}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
