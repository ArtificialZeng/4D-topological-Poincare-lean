import ClosedSeamHalfspace
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    let s := m.toString
    unless (s.startsWith "Mathlib") || (s.startsWith "Poincare4D") || (s.startsWith "DifferentialGeometry") ||
      (s.startsWith "Lean") || (s.startsWith "Init") || (s.startsWith "Std") || (s.startsWith "Batteries") ||
      (s.startsWith "Aesop") || (s.startsWith "Qq") || (s.startsWith "ProofWidgets") || (s.startsWith "ImportGraph") ||
      (s.startsWith "LeanSearchClient") || (s.startsWith "Plausible") || (s.startsWith "Lake") do
      IO.println s!"NONCANON\t{m}"
