import H67AuditR3

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let mut count := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless m.toString.startsWith "H67" && m.toString.endsWith "R3" do continue
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | throwError "Missing {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome ||
          (n.toString.splitOn "_unsafe_rec").length > 1 then
        throwError "Forbidden owned declaration {n} in {m}"
      count := count + 1
  unless count > 0 do throwError "No continuation declarations found"
  liftIO <| IO.println s!"H67 owned flags PASS: {count} declarations including audit module"
