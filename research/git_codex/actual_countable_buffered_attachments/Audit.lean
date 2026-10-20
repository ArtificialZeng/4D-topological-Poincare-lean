import ActualCountableColimit
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`ActualCountableTower, `LiteralSequentialColimit,
    `ActualCountableColimit]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy declaration: {n}"
        if ci.isAxiom then throwError "Unexpected owned mathematical axiom: {n}"
        count := count + 1
        unless seen.contains m do seen := seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing module in all-owned audit"
  if count < 80 then throwError "Unexpectedly small declaration set {count}"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.LiteralSequentialColimit.System
#check @Poincare4D.LiteralSequentialColimit.Colimit
#check @Poincare4D.LiteralSequentialColimit.realizationHomeomorph
#check @Poincare4D.CountableBufferedAttachments.actualSystem
#check @Poincare4D.CountableBufferedAttachments.actualColimit
#check @Poincare4D.CountableBufferedAttachments.actualCountableHomeomorph
#check @Poincare4D.CountableBufferedAttachments.actualCountableHomeomorph_ends
#check @Poincare4D.CountableBufferedAttachments.exists_actual_countable_buffered_attachments
#print axioms Poincare4D.LiteralSequentialColimit.realizationHomeomorph
#print axioms Poincare4D.CountableBufferedAttachments.actualCountableHomeomorph
#print axioms Poincare4D.CountableBufferedAttachments.exists_actual_countable_buffered_attachments
