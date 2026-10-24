import FiniteChartAvoidanceMain
open Poincare4D
local instance blockTopology {n : ℕ} (sign : Fin n → Bool) : TopologicalSpace (FiniteKinkPlumbing.Space sign) := inferInstance
variable (n : ℕ) (sign : Fin n → Bool)
#check FiniteKinkPlumbing.Space
#synth TopologicalSpace (FiniteKinkPlumbing.Space sign)
#synth TopologicalSpace ((FiniteKinkPlumbing.Space sign) × (FiniteKinkPlumbing.Space sign))
#synth T2Space (FiniteKinkPlumbing.Space sign)
