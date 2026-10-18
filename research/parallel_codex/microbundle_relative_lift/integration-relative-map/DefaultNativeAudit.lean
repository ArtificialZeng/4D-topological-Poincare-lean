import Poincare4D
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    IO.println s!"ENV\t{← IO.getEnv "LEAN_PATH"}"
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods : Array Name := #[`Poincare4D.Freedman.Smoothing.Microbundle.ConstantFamilyRaise, `Poincare4D.Freedman.Smoothing.Microbundle.RelativeConstantFamilyTransport, `Poincare4D.Freedman.Smoothing.Microbundle.RelativeInitialTransport, `Poincare4D.Freedman.Smoothing.Microbundle.RelativeMapHomotopyLift, `Poincare4D.Freedman.Smoothing.Microbundle.SupportedConstantFamilyRaise, `Poincare4D.Freedman.Smoothing.OpenImmersion.FormalImmersionReverse]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if m.toString.startsWith "Poincare4D." then
        liftIO <| IO.println s!"CENSUS\t{m}\t{n}"
      if mods.contains m then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ax.toList}"
