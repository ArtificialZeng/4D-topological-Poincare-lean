import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05G_BirthLegs

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact incoming pieces of the directed original belt arcs. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

/-- A zero coordinate vector in a genuine smooth chart is a stationary
point for every complete flow of that field. -/
theorem w2_swarm_chart_zero_fixed_5d
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    (Y : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {x : M} (e : OpenPartialHomeomorph M Euc5)
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ M)
    (hx : x ∈ e.source) (hzero : chartVec e Y.toFun (e x) = 0) :
    ∀ t : ℝ, Φ t x = x := by
  have hc : Y.IsIntegralCurve (fun _ : ℝ => x) Set.univ := by
    refine ⟨continuous_const.continuousOn,?_⟩
    intro t _ d hd hds
    have hde : HasDerivAt (fun _ : ℝ => e x) (chartVec e Y.toFun (e x)) t := by
      rw [hzero]
      exact hasDerivAt_const t _
    exact Y.hasDerivAt_chart_of_chart he hd continuousAt_const hx hds hde
  intro t
  let a := min t 0 - 1
  let b := max t 0 + 1
  have h0 : (0:ℝ) ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith [min_le_right t 0],by dsimp [b]; linarith [le_max_right t 0]⟩
  have ht : t ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith [min_le_left t 0],by dsimp [b]; linarith [le_max_left t 0]⟩
  have h₁ : Y.IsIntegralCurve (fun t => Φ t x) (Set.Ioo a b) :=
    ⟨(hΦ x).1.mono (Set.subset_univ _),fun s _ => (hΦ x).2 s (Set.mem_univ _)⟩
  have h₂ : Y.IsIntegralCurve (fun _ : ℝ => x) (Set.Ioo a b) :=
    ⟨continuous_const.continuousOn,fun s _ => hc.2 s (Set.mem_univ _)⟩
  exact Y.integralCurve_unique_of_Ioo h0 h₁ h₂ (hΦ0 _) t ht

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}

/-- The original directed belt arc realizes an exact transit from the
crossing-chart point to the middle circle, with all intermediate
points regular, using the chart-zero certificates at the old criticals. -/
theorem w2_swarm_original_belt_arc_integral_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Dg : W2DirectedMorseData5D S) (p : CappedInterior U)
    (B : W2SwarmBeltCircleData5D S Dg p)
    (hzero : ∀ x : CappedInterior U, IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) x →
      ∃ e : OpenPartialHomeomorph (CappedInterior U) Euc5,
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) ∧ x ∈ e.source ∧
          chartVec e Dg.X_self.toFun (e x) = 0)
    (hmid : ∀ θ, Dg.F_self (B.γ θ).1.1 = 5/2)
    (s : ℝ) (hs : s ∈ Set.Icc (-B.δ_keep) B.δ_keep) :
    W2SwarmTransit5D Dg.X_self
      {x | 1 < Dg.F_self x.1 ∧ Dg.F_self x.1 ≤ 5/2 ∧
        ¬ IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) x}
      (B.φ.symm (w2TradeCrossVec B.d_arc B.v s)) (B.γ s).1 := by
  obtain ⟨hT,hγ,hstay⟩ := B.hτ_arc s hs
  let T := B.τ_arc s
  let x := B.φ.symm (w2TradeCrossVec B.d_arc B.v s)
  let α := fun t => B.Φ t x
  have hxnorm : w2TradeCrossVec B.d_arc B.v s ∈ Metric.closedBall 0 B.R_ball := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have habs : |s| ≤ B.d_arc := by
      have hd := B.hδk_le.trans (min_le_left _ _)
      rw [abs_le]
      exact ⟨by linarith [hs.1,B.hd_pos],by linarith [hs.2,B.hd_pos]⟩
    exact (w2_trade_cross_vec_norm B.d_arc B.hd_pos B.v B.hv_norm s habs).trans (by linarith [B.hdR,B.hd_pos])
  have hxF : Dg.F_self x.1 = 1+B.d_arc^2 := by
    rw [B.hR_F _ hxnorm,w2_trade_cross_vec_quad B.d_arc B.v B.hv_norm s]
  have hlow : ∀ t ∈ Set.Icc 0 T, 1 < Dg.F_self (α t).1 := by
    intro t ht
    have he := B.hF_mono x ht.1
    change Dg.F_self (B.Φ 0 x).1 ≤ Dg.F_self (B.Φ t x).1 at he
    rw [B.hΦ0,hxF] at he
    exact (by nlinarith [sq_pos_of_pos B.hd_pos] : (1:ℝ) < 1+B.d_arc^2).trans_le he
  have hYX : ∀ t ∈ Set.Icc 0 T, B.Y.toFun (α t) = Dg.X_self.toFun (α t) := fun t ht =>
    B.hYX _ (hstay t ht).1 (hstay t ht).2.1 (hstay t ht).2.2
  have hcrit : ∀ t ∈ Set.Icc 0 T, ¬ IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) (α t) := by
    intro t ht hc
    obtain ⟨e,he,hes,hz⟩ := hzero _ hc
    have hz' : chartVec e B.Y.toFun (e (α t)) = 0 := by
      unfold chartVec at hz ⊢
      rw [e.left_inv hes] at hz
      rwa [e.left_inv hes,hYX t ht]
    have hfix := w2_swarm_chart_zero_fixed_5d B.Y B.Φ B.hΦ0 B.hΦcurve e he hes hz'
    have hxt : x = α t := by
      have hh := hfix (-t)
      change B.Φ (-t) (B.Φ t x) = α t at hh
      rwa [B.hΦadd,neg_add_cancel,B.hΦ0] at hh
    have hTt : α T = α t := by
      have hh := hfix T
      rw [← hxt] at hh
      exact hh.trans hxt
    have h := hmid s
    change (B.γ s).1 = α T at hγ
    rw [hγ,hTt,← hxt,hxF] at h
    linarith [B.hR_b]
  have hαY := B.hΦcurve x
  have hα : Dg.X_self.IsIntegralCurve α (Set.Ioo 0 T) := by
    refine ⟨hαY.1.mono (Set.subset_univ _),?_⟩
    intro t ht e he hes
    have hd := hαY.2 t (Set.mem_univ _) e he hes
    have hcv : chartVec e B.Y.toFun (e (α t)) = chartVec e Dg.X_self.toFun (e (α t)) := by
      unfold chartVec
      rw [e.left_inv hes,hYX t (Set.Ioo_subset_Icc_self ht)]
    rwa [hcv] at hd
  have hh := w2_swarm_transit_of_segment_5d (X := Dg.X_self)
    (K := {x | 1 < Dg.F_self x.1 ∧ Dg.F_self x.1 ≤ 5/2 ∧ ¬ IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) x})
    hT α (hαY.1.mono (Set.subset_univ _)) hα
    (fun t ht => ⟨hlow t ht,(hstay t ht).2.2,hcrit t ht⟩)
  change W2SwarmTransit5D Dg.X_self _ (B.Φ 0 x) (B.Φ T x) at hh
  rw [B.hΦ0,← hγ] at hh
  exact hh

#print axioms w2_swarm_chart_zero_fixed_5d
#print axioms w2_swarm_original_belt_arc_integral_5d
end Poincare4DModern.Outer
