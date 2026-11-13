import PCA2UniformData
import PCA2Coords2
open Set
open Poincare4D Poincare4D.ParentCollarLead Poincare4D.ParentCollarLead.PCA2
open Poincare4D.ThreeStageSmoothAtlas
open Poincare4D.GlobalSelfPlumbing (normalRadius)
set_option autoImplicit false
example {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ρ b : ℝ}
    (P : UniformPreparation (sign k) (ExplicitFiniteGeneratorTubes.radius sign k) ρ b)
    (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (hlo : 0 ≤ jSide j * (q.1.re - jTau j)) (hhi : jSide j * (q.1.re - jTau j) < P.η) :
    jDisk (sign k) (FiniteKinkPorts.center (k, j)) (jPolarR2 (sign k) j P.lam P.η q) ∈ cReg (k, j) := by
  apply disk_mem_of_polar
  all_goals aesop (config := {maxRuleApplications := 15})
