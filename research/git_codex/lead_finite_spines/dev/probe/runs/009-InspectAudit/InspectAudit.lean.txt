import AuditFiniteSpines
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut found := false
  for i in [0:env.header.moduleNames.size] do
    if env.header.moduleNames[i]! == `AuditFiniteSpines then
      found := true
      let names := env.header.moduleData[i]!.constNames
      liftIO <| IO.println s!"AUDIT_MODULE_OWN_CONSTANTS {names.size}"
      for name in names do
        let some ci := env.find? name | throwError "Missing audit declaration {name}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env name).isSome then
          throwError "Disallowed audit declaration {name}"
        let axs ← collectAxioms name
        unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
          throwError "Nonstandard audit axioms {name}"
  unless found do throwError "Audit module missing"
  liftIO <| IO.println "AUDIT_MODULE_SAFE_STD3_PASS"
#check @Poincare4D.FiniteSpinesAssembly.generatorEdgeFor
#check @Poincare4D.FiniteSpinesAssembly.allNodeSpines
#check @Poincare4D.FiniteSpinesAssembly.finiteSpines
