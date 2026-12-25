import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05H_ConnectingArcs
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade04B_LowerAndCancel

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact escape to a prescribed regular height by compact backward
descent, rather than assuming an arbitrary escape endpoint is low enough. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5
open private exists_backward_hit_below_one_5d from Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade04B_LowerAndCancel

/-- Compact critical-free descent reaches the designated lower section,
with a genuine forward transit from the hit point to the start. -/
theorem w2_swarm_backward_regular_band_transit_5d
    {M : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {F r : M → ℝ} (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F) (hr : Continuous r)
    {X : SmoothVectorField 5 M} (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
    (hpos : ∀ x, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {R : ℝ} (hR : 0 ≤ R)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r (γ b)-r (γ a)| ≤ R)
    {x : M} {a : ℝ} (ha : a < F x)
    (hK : IsCompact {z : M | a ≤ F z ∧ F z ≤ F x ∧ r z ≤ r x+R})
    (hreg : ∀ z, a ≤ F z → F z ≤ F x → ¬ IsCriticalPt 5 F z) :
    ∃ y, F y = a ∧ W2SwarmTransit5D X
      {z | a ≤ F z ∧ F z ≤ F x ∧ ¬ IsCriticalPt 5 F z} y x := by
  obtain ⟨Y,W,_,Φ,hW,hKW,_,_,_,hYW,_,⟨η,hη,hηrng,hηsmul⟩,hΦ0,hΦadd,hΦsm,hΦ⟩ :=
    exists_w2_compact_cutoff_flow_5d X hK isOpen_univ (Set.subset_univ _)
  obtain ⟨T,hT,hTF,hstay⟩ := exists_backward_hit_below_one_5d hF hr hnn hpos hR hspread
    hYW hη hηrng hηsmul hΦ0 hΦadd hΦsm hΦ ha le_rfl hK hKW hreg
  let γ := fun t => Φ t x
  have hc : ContinuousOn γ (Set.Icc T 0) := (hΦ x).1.mono (Set.subset_univ _)
  have hγ : X.IsIntegralCurve γ (Set.Ioo T 0) := by
    refine ⟨hc.mono Set.Ioo_subset_Icc_self,?_⟩
    intro t ht e he hs
    have hd := (hΦ x).2 t (Set.mem_univ _) e he hs
    have heq : chartVec e Y.toFun (e (γ t)) = chartVec e X.toFun (e (γ t)) := by
      unfold chartVec
      rw [e.left_inv hs,hYW _ (hstay t (Set.Ioo_subset_Icc_self ht)).2.2.2]
    rwa [heq] at hd
  refine ⟨γ T,hTF,?_⟩
  have ht := w2_swarm_transit_of_segment_5d hT γ hc hγ (K := {z | a ≤ F z ∧ F z ≤ F x ∧ ¬ IsCriticalPt 5 F z})
    (fun t ht => ⟨(hstay t ht).1,(hstay t ht).2.1,hreg _ (hstay t ht).1 (hstay t ht).2.1⟩)
  simpa [γ,hΦ0] using ht

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}

/-- Off-center belt angles give finite genuine regular transits from
a point strictly below directed height one to the original middle level. -/
theorem w2_swarm_original_belt_escape_integral_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Dg : W2DirectedMorseData5D S) (p : CappedInterior U)
    (B : W2SwarmBeltCircleData5D S Dg p)
    (hzero : ∀ x : CappedInterior U, IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) x →
      ∃ e : OpenPartialHomeomorph (CappedInterior U) Euc5,
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) ∧ x ∈ e.source ∧
          chartVec e Dg.X_self.toFun (e x) = 0)
    (hmid : ∀ θ, Dg.F_self (B.γ θ).1.1 = 5/2)
    (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 (2*Real.pi)) :
    ∃ x : CappedInterior U, Dg.F_self x.1 < 1 ∧
      W2SwarmTransit5D Dg.X_self
        {z | Dg.F_self z.1 ≤ 5/2 ∧ ¬ IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) z}
        x (B.γ θ).1 := by
  obtain ⟨T,hT,_,hbelow,hstay⟩ := B.hoff_esc θ ⟨hθ.1.le,hθ.2⟩ hθ.1.ne'
  let y := (B.γ θ).1
  let α := fun t => B.Φ t y
  have hY := B.hΦcurve y
  have hYX : ∀ t ∈ Set.Icc T 0, B.Y.toFun (α t) = Dg.X_self.toFun (α t) :=
    fun t ht => B.hYX _ (hstay t ht).1 (hstay t ht).2.1 (hstay t ht).2.2
  have hnc : ∀ t ∈ Set.Icc T 0, ¬ IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) (α t) := by
    intro t ht hcr
    obtain ⟨e,he,hes,hz⟩ := hzero _ hcr
    have hz' : chartVec e B.Y.toFun (e (α t)) = 0 := by
      unfold chartVec at hz ⊢
      rw [e.left_inv hes] at hz
      rwa [e.left_inv hes,hYX t ht]
    have hf := w2_swarm_chart_zero_fixed_5d B.Y B.Φ B.hΦ0 B.hΦcurve e he hes hz'
    have hy : y = α t := by
      have hh := hf (-t)
      change B.Φ (-t) (B.Φ t y) = α t at hh
      rwa [B.hΦadd,neg_add_cancel,B.hΦ0] at hh
    have hTt : α T = α t := by
      have hh := hf T
      rw [← hy] at hh
      exact hh.trans hy
    have hh := hbelow
    change Dg.F_self (α T).1 < 1 at hh
    rw [hTt,← hy] at hh
    have h := hmid θ
    change Dg.F_self y.1 = 5/2 at h
    linarith
  have hα : Dg.X_self.IsIntegralCurve α (Set.Ioo T 0) := by
    refine ⟨hY.1.mono (Set.subset_univ _),?_⟩
    intro t ht e he hs
    have hd := hY.2 t (Set.mem_univ _) e he hs
    have heq : chartVec e B.Y.toFun (e (α t)) = chartVec e Dg.X_self.toFun (e (α t)) := by
      unfold chartVec
      rw [e.left_inv hs,hYX t (Set.Ioo_subset_Icc_self ht)]
    rwa [heq] at hd
  refine ⟨α T,hbelow,?_⟩
  have h := w2_swarm_transit_of_segment_5d hT α (hY.1.mono (Set.subset_univ _)) hα
    (K := {z | Dg.F_self z.1 ≤ 5/2 ∧ ¬ IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) z})
    (fun t ht => ⟨(hstay t ht).2.2,hnc t ht⟩)
  simpa [α,y,B.hΦ0] using h

/-- Normalize the endpoint of the original off-center escape to height
0.40. The original escape may terminate on either side of this value. -/
theorem w2_swarm_original_belt_escape_at_040_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Dg : W2DirectedMorseData5D S) (p : CappedInterior U)
    (B : W2SwarmBeltCircleData5D S Dg p)
    (hzero : ∀ x : CappedInterior U, IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) x →
      ∃ e : OpenPartialHomeomorph (CappedInterior U) Euc5,
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) ∧ x ∈ e.source ∧
          chartVec e Dg.X_self.toFun (e x) = 0)
    (hmid : ∀ θ, Dg.F_self (B.γ θ).1.1 = 5/2)
    (hnn : ∀ x, 0 ≤ Dg.X_self.lieDeriv (Dg.F_self ∘ Subtype.val) x)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U, IsPosCollinearCurve Dg.X_self γ a b →
      |S.r_sm (γ b).1-S.r_sm (γ a).1| ≤ 4)
    (hK : ∀ b s, 0.40 ≤ b → b < 1 → IsCompact
      {z : CappedInterior U | 0.40 ≤ Dg.F_self z.1 ∧ Dg.F_self z.1 ≤ b ∧ S.r_sm z.1 ≤ s})
    (hreg : ∀ z : CappedInterior U, 0.40 ≤ Dg.F_self z.1 → Dg.F_self z.1 < 1 →
      ¬ IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) z)
    (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 (2*Real.pi)) :
    ∃ x : CappedInterior U, Dg.F_self x.1 = 0.40 ∧
      W2SwarmTransit5D Dg.X_self
        {z | 0.40 ≤ Dg.F_self z.1 ∧ Dg.F_self z.1 ≤ 5/2 ∧
          ¬ IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) z}
        x (B.γ θ).1 := by
  let F : CappedInterior U → ℝ := Dg.F_self ∘ Subtype.val
  let K := {z : CappedInterior U | (0.40:ℝ) ≤ F z ∧ F z ≤ 5/2 ∧ ¬ IsCriticalPt 5 F z}
  obtain ⟨x,hx,h⟩ := w2_swarm_original_belt_escape_integral_5d S Dg p B hzero hmid θ hθ
  have hy : (0.40:ℝ) < F (B.γ θ).1 := by
    change 0.40 < Dg.F_self (B.γ θ).1.1
    rw [hmid]; norm_num
  change F x < 1 at hx
  rcases lt_trichotomy (F x) (0.40:ℝ) with hlo | he | hhi
  · obtain ⟨z,hz,_,ht⟩ := w2_swarm_transit_split_height_5d Dg.F_self_smooth_int hnn h hlo hy
    exact ⟨z,hz,w2_swarm_transit_mono_5d ht (fun _ hz => ⟨hz.2,hz.1.1,hz.1.2⟩)⟩
  · have ht : W2SwarmTransit5D Dg.X_self K x (B.γ θ).1 := by
      obtain ⟨T,γ,I,hT,hI,hsub,hγ,hxγ,hyγ,hmem⟩ := h
      have hc := hγ.1.mono hsub
      have hcol := isPosCollinearCurve_of_isIntegralCurve hc
        ⟨hc.mono Set.Ioo_subset_Icc_self,fun t ht => hγ.2 t (hsub (Set.Ioo_subset_Icc_self ht))⟩
      have hm := isPosCollinearCurve_monotoneOn hcol Dg.F_self_smooth_int hnn
      refine ⟨T,γ,I,hT,hI,hsub,hγ,hxγ,hyγ,fun t ht => ⟨?_,(hmem t ht).1,(hmem t ht).2⟩⟩
      rw [← he,← hxγ]
      exact hm ⟨le_rfl,hT.le⟩ ht ht.1
    exact ⟨x,he,ht⟩
  · obtain ⟨z,hz,ht⟩ := w2_swarm_backward_regular_band_transit_5d Dg.F_self_smooth_int
      (S.r_sm_continuous.comp continuous_subtype_val) hnn Dg.X_self_pos (by norm_num : (0:ℝ) ≤ 4)
      hspread hhi (hK (F x) (S.r_sm x.1+4) hhi.le hx)
      (fun z hl hu => hreg z hl (hu.trans_lt hx))
    have ht' : W2SwarmTransit5D Dg.X_self K z x :=
      w2_swarm_transit_mono_5d ht (fun _ hh => ⟨hh.1,hh.2.1.trans (by linarith),hh.2.2⟩)
    have h' : W2SwarmTransit5D Dg.X_self K x (B.γ θ).1 := by
      obtain ⟨T,γ,I,hT,hI,hsub,hγ,hxγ,hyγ,hmem⟩ := h
      have hc := hγ.1.mono hsub
      have hcol := isPosCollinearCurve_of_isIntegralCurve hc
        ⟨hc.mono Set.Ioo_subset_Icc_self,fun t ht => hγ.2 t (hsub (Set.Ioo_subset_Icc_self ht))⟩
      have hm := isPosCollinearCurve_monotoneOn hcol Dg.F_self_smooth_int hnn
      refine ⟨T,γ,I,hT,hI,hsub,hγ,hxγ,hyγ,fun t ht => ⟨?_,(hmem t ht).1,(hmem t ht).2⟩⟩
      exact hhi.le.trans (by rw [← hxγ]; exact hm ⟨le_rfl,hT.le⟩ ht ht.1)
    exact ⟨z,hz,w2_swarm_transit_trans_5d ht' h'⟩

#print axioms w2_swarm_backward_regular_band_transit_5d
#print axioms w2_swarm_original_belt_escape_integral_5d
#print axioms w2_swarm_original_belt_escape_at_040_5d
end Poincare4DModern.Outer
