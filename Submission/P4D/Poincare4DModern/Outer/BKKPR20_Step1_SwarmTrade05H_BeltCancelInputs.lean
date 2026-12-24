import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05H_OppositeCancel

set_option maxSynthPendingDepth 3

noncomputable section


/-! Assemble the directed certificate from the old belt circle and the
prepared continuation into its born partner. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {P ι : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}

theorem w2_swarm_belt_cancel_inputs_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (Dg : W2DirectedMorseData5D S)
    (p q : ι → CappedInterior U) (B : ∀ i, W2SwarmBeltCircleData5D S Dg (p i))
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hcold : ∀ i, IsCriticalPt 5 (S.F_self ∘ Subtype.val) (p i))
    (hpd : ∀ i, Dg.F_self (p i).1 = 1)
    (hcdir : ∀ i, IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) (p i))
    (hzero : ∀ x : CappedInterior U, IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) x →
      ∃ e : OpenPartialHomeomorph (CappedInterior U) Euc5,
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) ∧ x ∈ e.source ∧
          chartVec e Dg.X_self.toFun (e x) = 0)
    (hmid : ∀ i θ, Dg.F_self ((B i).γ θ).1.1 = 5/2)
    (hnn : ∀ x, 0 ≤ Dg.X_self.lieDeriv (Dg.F_self ∘ Subtype.val) x)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U, IsPosCollinearCurve Dg.X_self γ a b →
      |S.r_sm (γ b).1-S.r_sm (γ a).1| ≤ 4)
    (hK : ∀ b s, 0.40 ≤ b → b < 1 → IsCompact
      {z : CappedInterior U | 0.40 ≤ Dg.F_self z.1 ∧ Dg.F_self z.1 ≤ b ∧ S.r_sm z.1 ≤ s})
    (hreg : ∀ z : CappedInterior U, 0.40 ≤ Dg.F_self z.1 → Dg.F_self z.1 < 1 →
      ¬ IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) z)
    {g : CappedInterior U → ℝ} {Y : SmoothVectorField 5 (CappedInterior U)}
    (hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g)
    (hYnn : ∀ x, 0 ≤ Y.lieDeriv g x)
    (hagree : ∀ x, Dg.F_self x.1 ≤ 2.28 →
      g x = Dg.F_self x.1 ∧ Y.toFun x = Dg.X_self.toFun x ∧
      (IsCriticalPt 5 g x ↔ IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) x))
    (hqcrit : ∀ i, IsCriticalPt 5 g (q i))
    (hqF : ∀ i, g (q i) ∈ Set.Ioo (2.35:ℝ) 2.49)
    (φ : ι → OpenPartialHomeomorph (CappedInterior U) Euc5)
    (Rq : ι → ℝ) (hRq : ∀ i, 0 < Rq i)
    (hφ : ∀ i, φ i ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U))
    (hcb : ∀ i, Metric.closedBall 0 (Rq i) ⊆ (φ i).target)
    (hz : ∀ i, (φ i).symm 0 = q i)
    (hφF : ∀ i y, y ∈ Metric.closedBall 0 (Rq i) → g ((φ i).symm y) = g (q i) + morseQuad 2 5 y)
    (hφX : ∀ i y, y ∈ Metric.closedBall 0 (Rq i) → chartVec (φ i) Y.toFun y = morseGrad2 2 y)
    (hφbox : ∀ i y, y ∈ Metric.closedBall 0 (Rq i) →
      (2.30:ℝ) < g ((φ i).symm y) ∧ g ((φ i).symm y) < 2.50 ∧
      |S.r_sm ((φ i).symm y).1-S.r_sm (p i).1| ≤ 17)
    (hcontinue : ∀ i θ (x : CappedInterior U), Dg.F_self x.1 < 2.28 →
      W2SwarmTransit5D Dg.X_self {z | 0.40 ≤ Dg.F_self z.1 ∧ Dg.F_self z.1 ≤ 5/2 ∧
        ¬ IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) z} x ((B i).γ θ).1 →
      W2SwarmTransit5D Y {z | 0.40 ≤ g z ∧ g z ≤ 2.55 ∧ ¬ IsCriticalPt 5 g z} x
        ((φ i).symm (mkEuc5 (-(Rq i/8)*Real.sin θ) ((Rq i/8)*Real.cos θ) 0 0 0))) :
    Nonempty (W2SwarmDirectedCancelInput5D g (S.r_sm ∘ Subtype.val) Y p q) := by
  obtain ⟨ha,hfin⟩ := w2_trade_critical_anchors_finite S.toBoundedSpread p hp hcold
  let Rp := fun i => (11/5:ℝ)*(B i).d_arc
  have hRp := fun i => w2_swarm_shrunk_belt_chart_height_5d S Dg (p i) (B i)
  have hp1 : ∀ i, Dg.F_self (p i).1 ≤ 2.28 := fun i => by rw [hpd]; norm_num
  have hpb : ∀ i y, y ∈ Metric.closedBall 0 (Rp i) → Dg.F_self ((B i).φ.symm y).1 ≤ 2.28 :=
    fun i y hy => le_trans ((hRp i).2.2 y hy).2.1.le (by norm_num)
  have htarget : ∀ i θ, mkEuc5 (-(Rq i/8)*Real.sin θ) ((Rq i/8)*Real.cos θ) 0 0 0 ∈
      Metric.closedBall 0 (Rq i) := by
    intro i θ
    rw [Metric.mem_closedBall,dist_zero_right]
    have hs := Real.sin_sq_add_cos_sq θ
    have hsq : ‖mkEuc5 (-(Rq i/8)*Real.sin θ) ((Rq i/8)*Real.cos θ) 0 0 0‖^2 = (Rq i/8)^2 := by
      rw [norm_sq_euc5]
      simp only [mkEuc5_zero,mkEuc5_one,mkEuc5_two,mkEuc5_three,mkEuc5_four]
      calc _ = (Rq i/8)^2*(Real.sin θ^2+Real.cos θ^2) := by ring
           _ = _ := by rw [hs,mul_one]
    nlinarith [norm_nonneg (mkEuc5 (-(Rq i/8)*Real.sin θ) ((Rq i/8)*Real.cos θ) 0 0 0), hRq i]
  have hrefine : ∀ i θ x, W2SwarmTransit5D Y {z | 0.40 ≤ g z ∧ g z ≤ 2.55 ∧ ¬ IsCriticalPt 5 g z} x
        ((φ i).symm (mkEuc5 (-(Rq i/8)*Real.sin θ) ((Rq i/8)*Real.cos θ) 0 0 0)) →
      W2SwarmTransit5D Y {z | 0.40 ≤ g z ∧ g z < 2.50 ∧ ¬ IsCriticalPt 5 g z} x
        ((φ i).symm (mkEuc5 (-(Rq i/8)*Real.sin θ) ((Rq i/8)*Real.cos θ) 0 0 0)) := by
    intro i θ x ht
    exact w2_swarm_transit_mono_5d (w2_swarm_transit_refine_upper_5d hg hYnn ht)
      (fun z hz => ⟨hz.1.1,lt_of_le_of_lt hz.2 (hφbox i _ (htarget i θ)).2.1,hz.1.2.2⟩)
  refine ⟨{
    hp_inj := hp, hq_inj := hq
    hp_crit := fun i => (hagree _ (hp1 i)).2.2.mpr (hcdir i)
    hq_crit := hqcrit
    hp_F := fun i => (hagree _ (hp1 i)).1.trans (hpd i)
    hq_F := hqF
    ha_lb := ha, ha_fin := hfin
    D_q := 17, hDq_nn := by norm_num
    hq_rad := fun i => by rw [← hz i]; exact (hφbox i 0 (Metric.mem_closedBall_self (hRq i).le)).2.2
    φ_p := fun i => (B i).φ
    φ_q := φ
    hφp_ma := fun i => (B i).hφ_ma
    hφq_ma := hφ
    R_p := Rp, R_q := Rq
    hRp_pos := fun i => (hRp i).1
    hRq_pos := hRq
    hcb_Rp := fun i => (Metric.closedBall_subset_closedBall (hRp i).2.1).trans (B i).hR_cb
    hcb_Rq := hcb
    hp_zero := fun i => (B i).hφ_symm0
    hq_zero := hz
    hφp_F := fun i y hy => by rw [(hagree _ (hpb i y hy)).1,(hagree _ (hp1 i)).1,hpd]; exact (B i).hR_F y (Metric.closedBall_subset_closedBall (hRp i).2.1 hy)
    hφp_X := fun i y hy => by unfold chartVec; rw [(hagree _ (hpb i y hy)).2.1]; exact (B i).hR_model y (Metric.closedBall_subset_closedBall (hRp i).2.1 hy)
    hφq_F := hφF, hφq_X := hφX
    v := fun i => (B i).v
    hv_norm := fun i => (B i).hv_norm
    d_arc := fun i => (B i).d_arc
    r_0 := fun i => Rq i/8
    δ_arc := fun i => (B i).δ_keep
    hd_pos := fun i => (B i).hd_pos
    hd_lt := fun _ => le_rfl
    hr0_pos := fun i => by positivity [hRq i]
    hr0_lt := fun i => by linarith [hRq i]
    hδarc_pos := fun i => (B i).hδk_pos
    hδarc_le := fun i => le_min ((B i).hδk_le.trans (min_le_left _ _)) (by have h := (B i).hδk_le.trans (min_le_right _ _); linarith [Real.pi_gt_three])
    hφp_box := fun i y hy => by
      rw [(hagree _ (hpb i y hy)).1]
      have hh := (hRp i).2.2 y hy
      exact ⟨hh.1,hh.2.1,by simp only [Function.comp_apply]; linarith [hh.2.2]⟩
    hφq_box := fun i y hy => let hh := hφbox i y hy; ⟨hh.1,hh.2.1,by simp only [Function.comp_apply]; linarith [hh.2.2]⟩
    hconn_arc := ?_
    hcirc_esc := ?_ }⟩
  · intro i s hs
    have hs' := Set.Ioo_subset_Icc_self hs
    have ht := w2_swarm_original_belt_arc_integral_5d S Dg (p i) (B i) hzero (hmid i) s hs'
    have hstart := (w2_swarm_original_cross_start_bound_5d S Dg (p i) (B i) s hs').2
    exact hrefine i s _ (hcontinue i s _ hstart (w2_swarm_transit_mono_5d ht
      (fun z hz => ⟨by linarith [hz.1],hz.2⟩)))
  · intro i θ hθ
    obtain ⟨x,hx,ht⟩ := w2_swarm_original_belt_escape_at_040_5d S Dg (p i) (B i) hzero (hmid i) hnn hspread hK hreg θ hθ
    have hx' : Dg.F_self x.1 ≤ 2.28 := by rw [hx]; norm_num
    exact ⟨x,(hagree x hx').1.trans hx,hrefine i θ _ (hcontinue i θ x (by rw [hx]; norm_num) ht)⟩

#print axioms w2_swarm_belt_cancel_inputs_5d
end Poincare4DModern.Outer
