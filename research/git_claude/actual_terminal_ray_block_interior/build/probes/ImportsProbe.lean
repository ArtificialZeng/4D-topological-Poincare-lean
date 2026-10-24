import TerminalRayBlockInterior
import TerminalRayBlockInteriorRaw
import Lean

/-! Diagnostic (no receipt): list every non-canonical module in the import closure. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let canonRoots : Array Name := #[`Poincare4D, `DifferentialGeometry, `Mathlib, `Lean, `Init, `Std, `Batteries,
    `Aesop, `Qq, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Plausible, `Lake]
  let mut k := 0
  for m in env.header.moduleNames do
    unless canonRoots.contains m.getRoot do
      liftIO <| IO.println s!"NONCANON\t{m}"
      k := k + 1
  liftIO <| IO.println s!"TOTAL_NONCANON\t{k}\tALL_MODULES\t{env.header.moduleNames.size}"
