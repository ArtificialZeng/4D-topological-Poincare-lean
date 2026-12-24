import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05H_PreparedTransits
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade04B_LowerAndCancel

set_option maxSynthPendingDepth 3

noncomputable section


/-! Directed cancellation certificates and their transport across the
opposite half of the cobordism. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {M ι : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
  [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]

structure W2SwarmDirectedCancelInput5D (F r_sm : M → ℝ)
    (X : SmoothVectorField 5 M) (p q : ι → M) where
  hp_inj : Function.Injective p
  hq_inj : Function.Injective q
  hp_crit : ∀ i, IsCriticalPt 5 F (p i)
  hq_crit : ∀ i, IsCriticalPt 5 F (q i)
  hp_F : ∀ i, F (p i) = 1
  hq_F : ∀ i, F (q i) ∈ Set.Ioo (2.35 : ℝ) (2.49 : ℝ)
  ha_lb : ∀ i, (-1 : ℝ) ≤ r_sm (p i)
  ha_fin : ∀ s : ℝ, {i : ι | r_sm (p i) ≤ s}.Finite
  D_q : ℝ
  hDq_nn : 0 ≤ D_q
  hq_rad : ∀ i, |r_sm (q i) - r_sm (p i)| ≤ D_q
  φ_p : ι → OpenPartialHomeomorph M Euc5
  φ_q : ι → OpenPartialHomeomorph M Euc5
  hφp_ma : ∀ i, φ_p i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M
  hφq_ma : ∀ i, φ_q i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M
  R_p : ι → ℝ
  R_q : ι → ℝ
  hRp_pos : ∀ i, 0 < R_p i
  hRq_pos : ∀ i, 0 < R_q i
  hcb_Rp : ∀ i, Metric.closedBall (0 : Euc5) (R_p i) ⊆ (φ_p i).target
  hcb_Rq : ∀ i, Metric.closedBall (0 : Euc5) (R_q i) ⊆ (φ_q i).target
  hp_zero : ∀ i, (φ_p i).symm 0 = p i
  hq_zero : ∀ i, (φ_q i).symm 0 = q i
  hφp_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_p i), F ((φ_p i).symm y) = F (p i) + morseQuad 1 5 y
  hφp_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_p i), chartVec (φ_p i) X.toFun y = morseGrad2 1 y
  hφq_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_q i), F ((φ_q i).symm y) = F (q i) + morseQuad 2 5 y
  hφq_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_q i), chartVec (φ_q i) X.toFun y = morseGrad2 2 y
  v : ι → Euc4
  hv_norm : ∀ i, ‖v i‖ = 1
  d_arc : ι → ℝ
  r_0 : ι → ℝ
  δ_arc : ι → ℝ
  hd_pos : ∀ i, 0 < d_arc i
  hd_lt : ∀ i, (11 / 5 : ℝ) * d_arc i ≤ R_p i
  hr0_pos : ∀ i, 0 < r_0 i
  hr0_lt : ∀ i, 4 * r_0 i < R_q i
  hδarc_pos : ∀ i, 0 < δ_arc i
  hδarc_le : ∀ i, δ_arc i ≤ min (d_arc i / 2) (Real.pi / 4)
  hφp_box : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_p i),
      (0.45 : ℝ) < F ((φ_p i).symm y) ∧ F ((φ_p i).symm y) < 1.55 ∧ |r_sm ((φ_p i).symm y) - r_sm (p i)| ≤ D_q + 1 / 2
  hφq_box : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_q i),
      (2.30 : ℝ) < F ((φ_q i).symm y) ∧ F ((φ_q i).symm y) < 2.50 ∧ |r_sm ((φ_q i).symm y) - r_sm (p i)| ≤ D_q + 1 / 2
  hconn_arc : ∀ i, ∀ s ∈ Set.Ioo (-(δ_arc i)) (δ_arc i),
      W2SwarmTransit5D X {x | (0.40:ℝ) ≤ F x ∧ F x < 2.50 ∧ ¬ IsCriticalPt 5 F x}
        ((φ_p i).symm (w2TradeCrossVec (d_arc i) (v i) s))
        ((φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin s) (r_0 i * Real.cos s) 0 0 0))
  hcirc_esc : ∀ i, ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), ∃ x, F x = 0.40 ∧
      W2SwarmTransit5D X {z | (0.40:ℝ) ≤ F z ∧ F z < 2.50 ∧ ¬ IsCriticalPt 5 F z}
        x ((φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin θ) (r_0 i * Real.cos θ) 0 0 0))

omit [SecondCountableTopology M] [LocallyCompactSpace M] in
/-- Any regular transit has height bounded above by its terminal point. -/
theorem w2_swarm_transit_refine_upper_5d
    {F : M → ℝ} {X : SmoothVectorField 5 M} {K : Set M} {x y : M}
    (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F)
    (hnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (h : W2SwarmTransit5D X K x y) :
    W2SwarmTransit5D X (K ∩ {z | F z ≤ F y}) x y := by
  obtain ⟨T,γ,I,hT,hI,hsub,hγ,hx,hy,hK⟩ := h
  have hc := hγ.1.mono hsub
  have hcol := isPosCollinearCurve_of_isIntegralCurve hc
    ⟨hc.mono Set.Ioo_subset_Icc_self,fun t ht => hγ.2 t (hsub (Set.Ioo_subset_Icc_self ht))⟩
  have hm := isPosCollinearCurve_monotoneOn hcol hF hnn
  refine ⟨T,γ,I,hT,hI,hsub,hγ,hx,hy,fun t ht => ⟨hK t ht,?_⟩⟩
  rw [← hy]
  exact hm ht ⟨hT.le,le_rfl⟩ ht.2

/-- Invoke the exact 04B engine with the transit formulation of the inputs. -/
theorem w2_swarm_cancel_prepared_directed_5d
    {F r : M → ℝ} {X : SmoothVectorField 5 M} {p q : ι → M}
    (A : W2SwarmDirectedCancelInput5D F r X p q)
    (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F) (hMorse : IsMorse 5 F)
    (hr : Continuous r)
    (hbd : ∀ x, -(1/2:ℝ) < F x ∧ F x < 11/2)
    (hK : ∀ a b s : ℝ, (0.25:ℝ) ≤ a → b ≤ 2.75 →
      IsCompact {x | a ≤ F x ∧ F x ≤ b ∧ r x ≤ s})
    (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
    (hpos : ∀ x, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {R : ℝ} (hR : 0 ≤ R)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r (γ b)-r (γ a)| ≤ R)
    (hother : ∀ x, IsCriticalPt 5 F x → (∀ i, x ≠ p i) → (∀ i, x ≠ q i) → 1.5 ≤ F x) :
    ∃ (g : M → ℝ) (Y : SmoothVectorField 5 M) (L : ℝ),
      0 ≤ L ∧ ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g ∧ IsMorse 5 g ∧
      (∀ x, -(1/2:ℝ) < g x ∧ g x < 11/2) ∧
      (∀ x, 0 ≤ Y.lieDeriv g x) ∧
      (∀ x, 0 < Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x) ∧
      (∀ x, IsCriticalPt 5 g x ↔ IsCriticalPt 5 F x ∧ (∀ i, x ≠ p i) ∧ (∀ i, x ≠ q i)) ∧
      (∀ x, IsCriticalPt 5 F x → (∀ i, x ≠ p i) → (∀ i, x ≠ q i) →
        g =ᶠ[𝓝 x] F ∧ Y.toFun =ᶠ[𝓝 x] X.toFun) ∧
      (∀ x, F x ≤ 0.45 → g x = F x ∧ Y.toFun x = X.toFun x) ∧
      (∀ x, 2.50 ≤ F x → g x = F x ∧ Y.toFun x = X.toFun x) ∧
      (∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve Y γ a b →
        |r (γ b)-r (γ a)| ≤ L) := by
  obtain ⟨g,Y,L,hL,hg,hm,hb,hy,hp,hc,he,hlo,hhi,_,hs⟩ :=
    w2_swarm_directed_lower_and_cancel_5d hF hMorse hr hbd hK hnn hpos hR hspread
      p q A.hp_inj A.hq_inj A.hp_crit A.hq_crit A.hp_F A.hq_F
      A.ha_lb A.ha_fin A.hDq_nn A.hq_rad hother
      A.φ_p A.φ_q A.hφp_ma A.hφq_ma A.R_p A.R_q A.hRp_pos A.hRq_pos
      A.hcb_Rp A.hcb_Rq A.hp_zero A.hq_zero A.hφp_F A.hφp_X A.hφq_F A.hφq_X
      A.v A.hv_norm A.d_arc A.r_0 A.δ_arc A.hd_pos A.hd_lt A.hr0_pos A.hr0_lt
      A.hδarc_pos A.hδarc_le A.hφp_box A.hφq_box
      (fun i s hs => w2_swarm_transit_mono_5d (L := {z | (0.40:ℝ) ≤ F z ∧ F z ≤ 2.55 ∧ ¬ IsCriticalPt 5 F z}) (A.hconn_arc i s hs)
        (fun z hz => ⟨hz.1,by linarith [hz.2.1],hz.2.2⟩))
      (fun i θ hθ => by
        obtain ⟨x,hx,ht⟩ := A.hcirc_esc i θ hθ
        obtain ⟨T,β,I,hT,hI,hsub,hβ,h0,hxβ,hmem⟩ :=
          w2_swarm_transit_terminal_time_5d ht
        exact ⟨T,β,I,hT,hI,hsub,hβ,h0,(congrArg F hxβ).trans hx,fun t ht =>
          ⟨(hmem t ht).1,by linarith [(hmem t ht).2.1],(hmem t ht).2.2⟩⟩)
      (K_avoid := ∅) isClosed_empty (by simp) (by simp) (by simp)
  exact ⟨g,Y,L,hL,hg,hm,hb,hy,hp,hc,he,hlo,hhi,hs⟩

#print axioms w2_swarm_transit_refine_upper_5d
#print axioms w2_swarm_cancel_prepared_directed_5d
end Poincare4DModern.Outer
