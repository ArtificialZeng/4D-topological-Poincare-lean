import LevelLoop

open Poincare4D.BingShrinking.Whitehead

-- Typecheck only the requested proposition. No proof is asserted.
#check (∃ γ : ContinuousMap Real.Angle (Real.Angle × ℂ),
  Function.Injective γ ∧ Set.range γ = levelLoop)
