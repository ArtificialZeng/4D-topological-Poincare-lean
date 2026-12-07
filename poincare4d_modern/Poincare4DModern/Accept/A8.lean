import Poincare4DModern.Core.OAI_A8_KinkyLayerChart4D

open scoped Manifold ContDiff Topology

/-- Main W2-A8 acceptance theorem: one kinky-disc layer chart lemma into an OAI
`TowerStage .partiallyCapped` in `ℂ × ℂ`, valid for any regular smooth immersed framed disc
with transverse interior self-intersections and no triple points in an oriented smooth 4-manifold. -/
theorem Poincare4DModern.Accept.a8_closed
    {M : Type} [MetricSpace M] [ChartedSpace Poincare4DModern.Core.Euc4 M]
    [IsManifold (𝓘(ℝ, Poincare4DModern.Core.Euc4)) ∞ M]
    (orient : Poincare4DModern.Core.SmoothOrientation4D M)
    {K : Set M} {b : Poincare4DModern.Core.FramedDiskBoundary M K}
    (f : Poincare4DModern.Core.CInfFramedDisc b)
    (h_reg : ∀ u ∈ Poincare4DModern.Core.ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Poincare4DModern.Core.Euc4
        (f.extMap (Poincare4DModern.Core.euc2ProdToEuc4 (u, 0))) ∘ f.extMap)
        (Poincare4DModern.Core.euc2ProdToEuc4 (u, 0))))
    (h_dp_open : ∀ u ∈ Poincare4DModern.Core.ClosedD2, ∀ v ∈ Poincare4DModern.Core.ClosedD2, u ≠ v →
      Poincare4DModern.Core.discCoreMap4D f u = Poincare4DModern.Core.discCoreMap4D f v →
      ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_dp_transv : ∀ u ∈ Poincare4DModern.Core.ClosedD2, ∀ v ∈ Poincare4DModern.Core.ClosedD2, u ≠ v →
      Poincare4DModern.Core.discCoreMap4D f u = Poincare4DModern.Core.discCoreMap4D f v →
      Poincare4DModern.DiffTop.IsManifoldTransverseAt 4
        (Poincare4DModern.Core.discCoreMap4D f) (Poincare4DModern.Core.discCoreMap4D f) u v)
    (h_no_triple : ∀ u ∈ Poincare4DModern.Core.ClosedD2, ∀ v ∈ Poincare4DModern.Core.ClosedD2,
      ∀ w ∈ Poincare4DModern.Core.ClosedD2,
      Poincare4DModern.Core.discCoreMap4D f u = Poincare4DModern.Core.discCoreMap4D f v →
      Poincare4DModern.Core.discCoreMap4D f u = Poincare4DModern.Core.discCoreMap4D f w →
      u = v ∨ u = w ∨ v = w)
    {Ω : Set M} (hΩ_open : IsOpen Ω) (hΩ_core : Set.range f.core ⊆ Ω)
    (g : OAI.DifferentialTopology.Handles.FramedCircle)
    (ψ : OAI.DifferentialTopology.Handles.complexTwoSpace → M)
    (h_collar : (ψ ∘ g.chart) =ᶠ[𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle]
      (f.extMap ∘ Poincare4DModern.Core.complexTwoToEuc4CLE_A8)) :
    ∃ (stage : OAI.DifferentialTopology.Handles.TowerStage .partiallyCapped)
      (W : Set OAI.DifferentialTopology.Handles.complexTwoSpace)
      (Φ : OAI.DifferentialTopology.Handles.complexTwoSpace → M),
      IsOpen W ∧
      stage.support ⊆ W ∧
      ContMDiffOn (𝓘(ℝ, OAI.DifferentialTopology.Handles.complexTwoSpace))
        (𝓘(ℝ, Poincare4DModern.Core.Euc4)) ∞ Φ W ∧
      Set.InjOn Φ W ∧
      (∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Poincare4DModern.Core.Euc4 (Φ y) ∘ Φ) y)) ∧
      (∀ U ⊆ W, IsOpen U → IsOpen (Φ '' U)) ∧
      Φ '' W ⊆ Ω ∧
      Set.range f.core ⊆ Φ '' W ∧
      Φ =ᶠ[𝓝ˢ g.support] ψ ∧
      OAI.DifferentialTopology.Handles.SameBoundaryGerm
        stage.surface.attachingBoundary.chart
        (g.chart ∘ OAI.DifferentialTopology.Handles.rotateNormal
          (OAIBridge.circlePow (-2 * Poincare4DModern.Core.discSelfInterTwist orient f))) ∧
      stage.surface.attachingBoundary.support = g.support ∧
      2 * stage.surface.sites.sites.ncard =
        (Poincare4DModern.Core.orderedDPSet4D (Poincare4DModern.Core.discCoreMap4D f)).ncard :=
  Poincare4DModern.Core.kinkyDisc_oai_stage_chart_general orient f h_reg h_dp_open h_dp_transv
    h_no_triple hΩ_open hΩ_core g ψ h_collar

/-- Untwisted exact boundary-germ corollary when `discSelfInterSignSum orient f = 0` (`k_+ = k_-`). -/
theorem Poincare4DModern.Accept.a8_closed_balanced
    {M : Type} [MetricSpace M] [ChartedSpace Poincare4DModern.Core.Euc4 M]
    [IsManifold (𝓘(ℝ, Poincare4DModern.Core.Euc4)) ∞ M]
    (orient : Poincare4DModern.Core.SmoothOrientation4D M)
    {K : Set M} {b : Poincare4DModern.Core.FramedDiskBoundary M K}
    (f : Poincare4DModern.Core.CInfFramedDisc b)
    (h_reg : ∀ u ∈ Poincare4DModern.Core.ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Poincare4DModern.Core.Euc4
        (f.extMap (Poincare4DModern.Core.euc2ProdToEuc4 (u, 0))) ∘ f.extMap)
        (Poincare4DModern.Core.euc2ProdToEuc4 (u, 0))))
    (h_dp_open : ∀ u ∈ Poincare4DModern.Core.ClosedD2, ∀ v ∈ Poincare4DModern.Core.ClosedD2, u ≠ v →
      Poincare4DModern.Core.discCoreMap4D f u = Poincare4DModern.Core.discCoreMap4D f v →
      ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_dp_transv : ∀ u ∈ Poincare4DModern.Core.ClosedD2, ∀ v ∈ Poincare4DModern.Core.ClosedD2, u ≠ v →
      Poincare4DModern.Core.discCoreMap4D f u = Poincare4DModern.Core.discCoreMap4D f v →
      Poincare4DModern.DiffTop.IsManifoldTransverseAt 4
        (Poincare4DModern.Core.discCoreMap4D f) (Poincare4DModern.Core.discCoreMap4D f) u v)
    (h_no_triple : ∀ u ∈ Poincare4DModern.Core.ClosedD2, ∀ v ∈ Poincare4DModern.Core.ClosedD2,
      ∀ w ∈ Poincare4DModern.Core.ClosedD2,
      Poincare4DModern.Core.discCoreMap4D f u = Poincare4DModern.Core.discCoreMap4D f v →
      Poincare4DModern.Core.discCoreMap4D f u = Poincare4DModern.Core.discCoreMap4D f w →
      u = v ∨ u = w ∨ v = w)
    (h_bal : Poincare4DModern.Core.discSelfInterSignSum orient f = 0)
    {Ω : Set M} (hΩ_open : IsOpen Ω) (hΩ_core : Set.range f.core ⊆ Ω)
    (g : OAI.DifferentialTopology.Handles.FramedCircle)
    (ψ : OAI.DifferentialTopology.Handles.complexTwoSpace → M)
    (h_collar : (ψ ∘ g.chart) =ᶠ[𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle]
      (f.extMap ∘ Poincare4DModern.Core.complexTwoToEuc4CLE_A8)) :
    ∃ (stage : OAI.DifferentialTopology.Handles.TowerStage .partiallyCapped)
      (W : Set OAI.DifferentialTopology.Handles.complexTwoSpace)
      (Φ : OAI.DifferentialTopology.Handles.complexTwoSpace → M),
      IsOpen W ∧
      stage.support ⊆ W ∧
      ContMDiffOn (𝓘(ℝ, OAI.DifferentialTopology.Handles.complexTwoSpace))
        (𝓘(ℝ, Poincare4DModern.Core.Euc4)) ∞ Φ W ∧
      Set.InjOn Φ W ∧
      (∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Poincare4DModern.Core.Euc4 (Φ y) ∘ Φ) y)) ∧
      (∀ U ⊆ W, IsOpen U → IsOpen (Φ '' U)) ∧
      Φ '' W ⊆ Ω ∧
      Set.range f.core ⊆ Φ '' W ∧
      Φ =ᶠ[𝓝ˢ g.support] ψ ∧
      OAI.DifferentialTopology.Handles.SameBoundaryGerm
        stage.surface.attachingBoundary.chart g.chart ∧
      stage.surface.attachingBoundary.support = g.support ∧
      2 * stage.surface.sites.sites.ncard =
        (Poincare4DModern.Core.orderedDPSet4D (Poincare4DModern.Core.discCoreMap4D f)).ncard :=
  Poincare4DModern.Core.kinkyDisc_oai_stage_chart_balanced orient f h_reg h_dp_open h_dp_transv
    h_no_triple h_bal hΩ_open hΩ_core g ψ h_collar

/-- Concrete balanced 2-kink non-vacuity witness (`k_+ = 1, k_- = 1`, Lead Decisions 8 & 9). -/
theorem Poincare4DModern.Accept.a8_nonvacuous :
    ∃ (b : Poincare4DModern.Core.FramedDiskBoundary Poincare4DModern.Core.Euc4 ∅)
      (f : Poincare4DModern.Core.CInfFramedDisc b)
      (g : OAI.DifferentialTopology.Handles.FramedCircle)
      (ψ : OAI.DifferentialTopology.Handles.complexTwoSpace → Poincare4DModern.Core.Euc4)
      (stage : OAI.DifferentialTopology.Handles.TowerStage .partiallyCapped)
      (W : Set OAI.DifferentialTopology.Handles.complexTwoSpace)
      (Φ : OAI.DifferentialTopology.Handles.complexTwoSpace → Poincare4DModern.Core.Euc4),
      Poincare4DModern.Core.discSelfInterSignSum Poincare4DModern.Core.stdSmoothOrientation4D f = 0 ∧
      stage.surface.sites.sites.ncard = 2 ∧
      IsOpen W ∧
      stage.support ⊆ W ∧
      ContMDiffOn (𝓘(ℝ, OAI.DifferentialTopology.Handles.complexTwoSpace))
        (𝓘(ℝ, Poincare4DModern.Core.Euc4)) ∞ Φ W ∧
      Set.InjOn Φ W ∧
      (∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Poincare4DModern.Core.Euc4 (Φ y) ∘ Φ) y)) ∧
      (∀ U ⊆ W, IsOpen U → IsOpen (Φ '' U)) ∧
      Set.range f.core ⊆ Φ '' W ∧
      Φ =ᶠ[𝓝ˢ g.support] ψ ∧
      OAI.DifferentialTopology.Handles.SameBoundaryGerm
        stage.surface.attachingBoundary.chart g.chart ∧
      g.chart = id :=
  Poincare4DModern.Core.kinkyDisc_oai_stage_chart_nonvacuous

#print axioms Poincare4DModern.Accept.a8_closed
#print axioms Poincare4DModern.Accept.a8_closed_balanced
#print axioms Poincare4DModern.Accept.a8_nonvacuous
