import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05I_InteriorBounds
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05B_CollarFinalize

set_option maxSynthPendingDepth 3

noncomputable section


/-! Inputs and output certificates for the remaining global survivor shifts.
This module does not postulate the escape of any stable or unstable sphere. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}

omit [SecondCountableTopology P] in
theorem w2_swarm_survivor_radial_slabs_5d
    (T : WallTrappedSelfIndexedStructure hU D eU δ)
    (A : W2SwarmUnleveledSurvivors5D T) :
    ∀ a b s : ℝ, -(1/2:ℝ) < a → b < 11/2 →
      IsCompact {x : CappedInterior U | a ≤ A.g x ∧ A.g x ≤ b ∧ T.r_sm x.1 ≤ s} := by
  intro a b s ha hb
  let F := T.F_self ∘ (Subtype.val : CappedInterior U → CappedCylinder U)
  let r := T.r_sm ∘ (Subtype.val : CappedInterior U → CappedCylinder U)
  let l := min a (0.45:ℝ)
  let u := max b (4.55:ℝ)
  have hl : -(1/2:ℝ) < l := lt_min ha (by norm_num)
  have hu : u < 11/2 := max_lt hb (by norm_num)
  have hK : ∀ s, IsCompact {z | l ≤ F z ∧ F z ≤ u ∧ r z ≤ s} := by
    intro t
    convert T.toBoundedSpread.compact_int_band_sublevel t l u hl hu using 1
    ext z
    simp only [Set.mem_ofPred_eq,F,r,Function.comp_apply]
    tauto
  exact w2_swarm_compact_radial_slabs_of_band_edit A.hg.continuous T.r_sm_smooth_int.continuous hK
    (fun x hx => (A.hends x (hx.imp (fun h => (h.le.trans (min_le_right _ _)))
      (fun h => (le_max_right _ _).trans h.le))).1)
    a b s (min_le_left _ _) (le_max_left _ _)

omit [SecondCountableTopology P] in
theorem w2_swarm_survivor_finite_crit_5d
    (T : WallTrappedSelfIndexedStructure hU D eU δ)
    (A : W2SwarmUnleveledSurvivors5D T) (s : ℝ) :
    {x : CappedInterior U | IsCriticalPt 5 A.g x ∧ T.r_sm x.1 ≤ s}.Finite := by
  have hK := w2_swarm_survivor_radial_slabs_5d T A 1 4 s (by norm_num) (by norm_num)
  have hfin := criticalPoints_inter_compact_finite (A.hg.of_le (by norm_num)) hK
    (A.hm.mono (Set.subset_univ _))
  apply hfin.subset
  intro x hx
  have hc : 1 ≤ A.g x ∧ A.g x ≤ 4 := by
    rcases A.hcharts x hx.1 with ⟨h,_⟩|⟨h,_⟩ <;> rcases h with h|h
    · rw [h]; norm_num
    · exact ⟨by linarith [h.1],by linarith [h.2]⟩
    · rw [h]; norm_num
    · exact ⟨by linarith [h.1],by linarith [h.2]⟩
  exact ⟨⟨hc.1,hc.2,hx.2⟩,hx.1⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- Split an adapted germ chart into a genuine open chart with its
entire target contained in the region of exact quadratic normal form. -/
theorem w2_swarm_germ_to_collar_chart_5d
    {g : CappedInterior U → ℝ} {Y : SmoothVectorField 5 (CappedInterior U)}
    {p : CappedInterior U} {k : ℕ}
    (h : W2SwarmAdaptedGerm5D g Y p k) :
    ∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
      p ∈ φ.source ∧ φ p = 0 ∧
      ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ φ.source ∧
      ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ.symm φ.target ∧
      ∀ y ∈ φ.target, g (φ.symm y) = g p + morseQuad k 5 y := by
  obtain ⟨φ,R,hφ,hs,h0,hR,hcb,hq,_⟩ := h
  let V := φ.source ∩ φ ⁻¹' Metric.ball (0:Euc5) R
  have hV : IsOpen V := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  let ψ := φ.restr V
  have hsrc : ψ.source = V := by
    rw [OpenPartialHomeomorph.restr_source,hV.interior_eq]
    exact Set.inter_eq_right.mpr Set.inter_subset_left
  have htgt : ψ.target = Metric.ball (0:Euc5) R := by
    ext y
    constructor
    · intro hy
      have h1 : y ∈ φ.target := hy.1
      have h2 : φ.symm y ∈ V := by have hh := hy.2; rwa [Set.mem_preimage,hV.interior_eq] at hh
      have h3 : φ (φ.symm y) ∈ Metric.ball (0:Euc5) R := h2.2
      rwa [φ.right_inv h1] at h3
    · intro hy
      have h1 := hcb (Metric.ball_subset_closedBall hy)
      refine ⟨h1,?_⟩
      rw [Set.mem_preimage,hV.interior_eq]
      exact ⟨φ.map_target h1,by change φ (φ.symm y) ∈ Metric.ball 0 R; rwa [φ.right_inv h1]⟩
  have hφ_sm : ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ φ.source :=
    (contMDiffOn_of_mem_maximalAtlas hφ).of_le (by simp)
  have hφs_sm : ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ.symm φ.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).of_le (by simp)
  refine ⟨ψ,by rw [hsrc]; exact ⟨hs,by change φ p ∈ Metric.ball 0 R; rw [h0]; exact Metric.mem_ball_self hR⟩,
    h0,hφ_sm.mono (by rw [hsrc]; exact Set.inter_subset_left),
    hφs_sm.mono (by rw [htgt]; exact Metric.ball_subset_closedBall.trans hcb),
    fun y hy => hq y (Metric.ball_subset_closedBall (htgt ▸ hy))⟩

/-- Exact finalizer once the actual survivor certificate is leveled. -/
theorem w2_swarm_finalize_leveled_survivors_5d
    (T : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D T)
    (A : W2SwarmUnleveledSurvivors5D T)
    (hExact : ∀ p, IsCriticalPt 5 A.g p → (A.g p = 2 ∧ W2SwarmAdaptedGerm5D A.g A.Y p 2) ∨
      (A.g p = 3 ∧ W2SwarmAdaptedGerm5D A.g A.Y p 3)) :
    ∃ (V : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D V),
      V.Wctrl = T.Wctrl ∧ V.r_sm = T.r_sm ∧ W2Pure23 V ∧ W2SameLevel V ∧ W2CollarVertical5D C' := by
  refine w2_swarm_finalize_trade_with_vertical_collars_5d T C A.g A.Y A.R A.hR A.hg A.hm A.hb A.hnn A.hpos A.hspread
    (fun x hx => A.hends x (hx.imp (fun h => by linarith) (fun h => by linarith)))
    (w2_swarm_survivor_interior_bounds_5d T A) ?_
  intro p hp
  rcases hExact p hp with ⟨hv,hg⟩|⟨hv,hg⟩
  · obtain ⟨φ,hp,h0,hs,hss,hq⟩ := w2_swarm_germ_to_collar_chart_5d hg
    exact ⟨2,φ,Or.inl rfl,by norm_num; exact hv,hp,h0,hs,hss,hq⟩
  · obtain ⟨φ,hp,h0,hs,hss,hq⟩ := w2_swarm_germ_to_collar_chart_5d hg
    exact ⟨3,φ,Or.inr rfl,by norm_num; exact hv,hp,h0,hs,hss,hq⟩

#print axioms w2_swarm_survivor_radial_slabs_5d
#print axioms w2_swarm_survivor_finite_crit_5d
#print axioms w2_swarm_germ_to_collar_chart_5d
#print axioms w2_swarm_finalize_leveled_survivors_5d
end Poincare4DModern.Outer
