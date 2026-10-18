import OriginalLocalExtension
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let n := `OpenPartialHomeomorph.restrOpen.congr_simp
  unless env.contains n do throwError "Expected generated declaration is absent: {n}"
  let some i := env.getModuleIdxFor? n | throwError "No imported owner for {n}"
  let owner := env.header.moduleNames[i.toNat]!
  let axs ← collectAxioms n
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
  liftIO <| IO.println s!"OWNERSHIP\t{n}\t{owner}\t{← findOLean owner}\t{axs.toList}"
