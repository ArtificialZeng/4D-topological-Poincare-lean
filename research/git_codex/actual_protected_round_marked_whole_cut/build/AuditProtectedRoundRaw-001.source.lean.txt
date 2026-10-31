import ProtectedRoundWholeCutMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProtectedRoundMarkedWholeCutGate
theorem actual_factory : ActualProtectedRoundMarkedWholeCut.protectedRoundMarkedWholeCutFactoryTarget :=
  ActualProtectedRoundMarkedWholeCut.protectedRoundMarkedWholeCutFactoryTarget_holds
end Poincare4D.ActualProtectedRoundMarkedWholeCutGate
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ProtectedRoundWholeCutTarget, `AuditProtectedRoundRaw]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditProtectedRoundRaw
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  liftIO <| IO.println s!"OWNED_ALL {count} private {priv} generated {gen} STD3 {allowed}"
