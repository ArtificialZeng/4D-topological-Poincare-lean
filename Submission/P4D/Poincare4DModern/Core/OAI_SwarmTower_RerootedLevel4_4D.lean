import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_RerootedActualChart4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_Level4FromActual4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Direct all-terminal Level-4 relative generic cores attached to the
actual re-rooted full-guard three-level chart. No geometric chart premise
is left for this initial Level-4 regularization. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold
theorem swarm_exists_actual_rerooted_threeLevel_with_level4_cores
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing)))
    (k : OG.κ)
    (ε_T : ControlRadius)
    (hδ : ∀ t, δ_out t ≤ chainControlRadius ε_T 3 (by omega) t)
    (hη : ∀ t, η_fill t ≤ chainControlRadius ε_T 3 (by omega) t) :
    ∃ T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k,
    ∀ j : T.tower.Terminal,
    ∃ (g : Euc2 → M) (V : Set Euc2) (d : ℝ),
      IsOpen V ∧ ClosedD2 ⊆ V ∧ d < 1 ∧
      ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ g V ∧
      (∀ u : Euc2, d ≤ ‖u‖ → ‖u‖ ≤ 1 →
        g u = T.Φ ((T.tower.terminalBoundary j).chart (oaiEuc2Iso u,0))) ∧
      Disjoint (g '' ClosedD2) OG.obstacleWExt ∧
      HasControlDiameter r ε_T (g '' ClosedD2) ∧
      (∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g u) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g g u v) ∧
      {p : Euc2 × Euc2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
        p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g u = g v →
        ‖u‖ < 1 ∧ ‖v‖ < 1) := by
  obtain ⟨T⟩ := swarm_exists_actual_rerooted_threeLevel E hGW hGW_int hN₀_disj hPair k
  refine ⟨T,?_⟩
  exact swarm_level4_actual_relative_cores_of_controlled_chart E k T.tower T.Φ
    T.openW (subset_union_left.trans T.base_sub) T.smooth T.regular T.injective
    T.terminal_sub ε_T hδ hη

#print axioms swarm_exists_actual_rerooted_threeLevel_with_level4_cores
end Poincare4DModern.Core
