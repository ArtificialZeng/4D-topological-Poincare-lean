import PCA2Main
import PCA2Width
open Set
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas
open PCA2
set_option autoImplicit false
-- Diagnostic only: the exact requested theorem; no official build until every obligation closes.
example (hJ : junctionUniformTarget) : pcollA2TargetR2 := by
  intro n sign k N ε₀ hε₀
  obtain ⟨ρ, b, P, hδρ, hρ16, hρout, hεle, hεsub⟩ := prepare_uniform_tube hJ sign k ε₀ hε₀
  have hcone : ∀ j q, q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
      0 ≤ jSide j * (q.1.re - jTau j) → jSide j * (q.1.re - jTau j) < P.η →
      jDisk (sign k) (FiniteKinkPorts.center (k, j)) (jPolarR2 (sign k) j P.lam P.η q) ∈ cReg (k, j) := by
    intro j q hq hlo hhi
    apply disk_mem_of_polar
    all_goals aesop (config := {maxRuleApplications := 15})
  let C := parameters_of_cones P hρout hεsub hcone
  refine ⟨{
    ε := P.ε, ε_pos := P.ε_pos, ε_lt := P.ε_lt, ε_small := P.ε_small,
    η₀ := P.η, η₀_pos := P.η_pos, η₀_small := P.η_small,
    κ := P.κ, lam := P.lam, lam_profile := P.profile, cone_fits := P.cone_fits,
    G := pieceMap C N,
    periodic := fun q _ => pieceMap_periodic C N q,
    trace := fun q hq h0 hz => pieceMap_trace C N q hq h0 hz,
    local_formula := fun q hq hd hlo hhi => pieceMap_local_formula C N q hq hd hlo hhi,
    outside_formula := fun q hq hd hlo hhi => pieceMap_outside_formula C N q hq hd hlo hhi,
    cone_formula := fun j q hq hd hlo hhi => pieceMap_cone_formula C N j q hq hd hlo hhi,
    inj := ?_, emb := ?_, boundary := ?_, off_tubes := ?_, off_outer := ?_, smooth_neg := ?_ }, hεle⟩
  all_goals aesop (config := {maxRuleApplications := 10})
end Poincare4D.ParentCollarLead
