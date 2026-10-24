import ClosedReadoutTransitions
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let canon : Array Name := #[`Mathlib, `Poincare4D, `DifferentialGeometry, `Lean, `Init, `Std, `Batteries,
    `Aesop, `Qq, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Plausible, `Lake]
  for m in env.header.moduleNames do
    unless canon.contains m.getRoot do IO.println s!"NONCANON\t{m}"
