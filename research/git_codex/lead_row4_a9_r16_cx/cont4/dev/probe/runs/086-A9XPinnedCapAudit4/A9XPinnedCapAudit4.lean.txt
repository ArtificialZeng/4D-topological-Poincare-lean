import A9XPinnedCap4
import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let some idx := env.header.moduleNames.idxOf? `A9XPinnedCap4
    | throwError "Missing pinned cap producer module"
  let names := env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.A9X
  for n in #[ns ++ `positivePinnedOutputR32,ns ++ `negativePinnedOutputR32,
    ns ++ `positivePinnedGluedCapR32,ns ++ `negativePinnedGluedCapR32] do
    unless names.contains n do throwError "Missing pinned cap producer {n}"
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let mut axs : Std.HashSet Name := {}
  for n in names do
    let some c := env.find? n | throwError "Missing declaration {n}"
    if c.isAxiom || c.isUnsafe || c.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed declaration {n}"
    for ax in ← Lean.collectAxioms n do
      unless allowed.contains ax do throwError "Unexpected closure axiom {ax} in {n}"
      axs := axs.insert ax
  logInfo m!"A9X_PINNED_CAP_AUDIT4_PASS OWNED {names.size} CLOSURE_AXIOMS {axs.toArray}"
