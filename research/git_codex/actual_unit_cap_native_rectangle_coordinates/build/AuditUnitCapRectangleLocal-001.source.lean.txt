import UnitCapRectangleTopology
import UnitCapRectangleBottomCompatibility
import UnitCapRectangleSides
import Lean

namespace Poincare4D.ActualUnitCapRectangleLocalGate
theorem source_coverage_anchor : True := True.intro
end Poincare4D.ActualUnitCapRectangleLocalGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UnitCapRectangleTarget,`UnitCapRectangleAlgebra,
    `UnitCapRectangleSides,`UnitCapRectangleTopology,`UnitCapRectangleBottomCompatibility,
    `AuditUnitCapRectangleLocal]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (name,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditUnitCapRectangleLocal
    if owned.contains m then
      let axs ← collectAxioms name
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {name}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unsafe/unproved/partial/implemented owned declaration {name}"
      count := count+1
      if isPrivateName name then priv := priv+1
      if name.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT_LOCAL {m} {name} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing local owned module {m}"
  liftIO <| IO.println s!"LOCAL_OWNED {count} private {priv} generated {gen} MODULES {owned.size} STD3 {allowed}"
