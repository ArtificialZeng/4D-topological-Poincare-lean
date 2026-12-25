import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05H_DualCancel

set_option maxSynthPendingDepth 3

noncomputable section


/-! The reverse cancellation uses the untouched upper half after the
first directed cancellation. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5
open private isCriticalPt_and_isMorse_affine_5d from Submission.P4D.Poincare4DModern.Outer.WallTrappedSelfIndex5D

variable {M ι κ : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
  [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]

omit [SecondCountableTopology M] [LocallyCompactSpace M] in
theorem w2_swarm_neg_spread_5d {r : M → ℝ} {X : SmoothVectorField 5 M} {R : ℝ}
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r (γ b)-r (γ a)| ≤ R) :
    ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X.neg γ a b →
      |r (γ b)-r (γ a)| ≤ R := by
  intro a b hab γ hγ
  have ht : IsPosCollinearCurve X (fun t => γ (a+b-t)) a b := by
    refine ⟨hγ.1.comp (continuous_const.sub continuous_id).continuousOn (fun t ht => ?_),?_⟩
    · exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
    · intro t ht
      obtain ⟨c,hc,hd⟩ := hγ.2 (a+b-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
      refine ⟨c,hc,fun e he hs => ?_⟩
      have hh : HasDerivAt (fun τ : ℝ => a+b-τ) (-1:ℝ) t := by
        simpa using (hasDerivAt_id t).const_sub (a+b)
      have h := (hd e he hs).scomp t hh
      have heq : chartVec e X.neg.toFun (e (γ (a+b-t))) =
          -chartVec e X.toFun (e (γ (a+b-t))) := by
        unfold chartVec SmoothVectorField.neg SmoothVectorField.smul
        rw [e.left_inv hs,map_smul,map_smul,neg_one_smul]
      rw [heq,smul_neg,neg_one_smul,neg_neg] at h
      exact h
  have h := hspread a b hab _ ht
  change |r (γ (a+b-b))-r (γ (a+b-a))| ≤ R at h
  rwa [show a+b-b=a by ring,show a+b-a=b by ring,abs_sub_comm] at h

omit [SecondCountableTopology M] [LocallyCompactSpace M] in
theorem w2_swarm_reflect_morse_5d {F : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F) (hm : IsMorse 5 F) :
    IsMorse 5 (fun x => 5-F x) := by
  have he : (fun x => 5-F x) = fun x => (-1:ℝ)*F x+5 := by funext x; ring
  rw [he]
  exact (isCriticalPt_and_isMorse_affine_5d hF (a := -1) (b := 5) (by norm_num)).2 hm

/-- Every chart and transit in a directed input lies below 2.50;
agreement on this half therefore transfers the entire certificate. -/
def w2_swarm_cancel_input_of_agreement_5d
    {F g r : M → ℝ} {X Y : SmoothVectorField 5 M} {p q : ι → M}
    (A : W2SwarmDirectedCancelInput5D F r X p q)
    (h : ∀ x, F x < 2.50 → g x = F x ∧ Y.toFun x = X.toFun x ∧
       (IsCriticalPt 5 g x ↔ IsCriticalPt 5 F x)) :
    W2SwarmDirectedCancelInput5D g r Y p q := by
  have hp : ∀ i, F (p i) < 2.50 := fun i => by rw [A.hp_F]; norm_num
  have hq : ∀ i, F (q i) < 2.50 := fun i => lt_trans (A.hq_F i).2 (by norm_num)
  have hpbox : ∀ i y, y ∈ Metric.closedBall 0 (A.R_p i) →
      F ((A.φ_p i).symm y) < 2.50 := fun i y hy => lt_trans (A.hφp_box i y hy).2.1 (by norm_num)
  have hqbox : ∀ i y, y ∈ Metric.closedBall 0 (A.R_q i) →
      F ((A.φ_q i).symm y) < 2.50 := fun i y hy => (A.hφq_box i y hy).2.1
  have htr : ∀ x y, W2SwarmTransit5D X {z | 0.40 ≤ F z ∧ F z < 2.50 ∧ ¬ IsCriticalPt 5 F z} x y →
      W2SwarmTransit5D Y {z | 0.40 ≤ g z ∧ g z < 2.50 ∧ ¬ IsCriticalPt 5 g z} x y := by
    intro x y ht
    exact w2_swarm_transit_mono_5d (w2_swarm_transit_transfer_5d ht
      (fun z hz => (h z hz.2.1).2.1.symm))
      (fun z hz => by change 0.40 ≤ g z ∧ g z < 2.50 ∧ ¬ IsCriticalPt 5 g z; rw [(h z hz.2.1).1,(h z hz.2.1).2.2]; exact hz)
  exact {
    A with
    hp_crit := fun i => (h _ (hp i)).2.2.mpr (A.hp_crit i)
    hq_crit := fun i => (h _ (hq i)).2.2.mpr (A.hq_crit i)
    hp_F := fun i => (h _ (hp i)).1.trans (A.hp_F i)
    hq_F := fun i => by rw [(h _ (hq i)).1]; exact A.hq_F i
    hφp_F := fun i y hy => by rw [(h _ (hpbox i y hy)).1,(h _ (hp i)).1]; exact A.hφp_F i y hy
    hφq_F := fun i y hy => by rw [(h _ (hqbox i y hy)).1,(h _ (hq i)).1]; exact A.hφq_F i y hy
    hφp_X := fun i y hy => by unfold chartVec; rw [(h _ (hpbox i y hy)).2.1]; exact A.hφp_X i y hy
    hφq_X := fun i y hy => by unfold chartVec; rw [(h _ (hqbox i y hy)).2.1]; exact A.hφq_X i y hy
    hφp_box := fun i y hy => by rw [(h _ (hpbox i y hy)).1]; exact A.hφp_box i y hy
    hφq_box := fun i y hy => by rw [(h _ (hqbox i y hy)).1]; exact A.hφq_box i y hy
    hconn_arc := fun i s hs => htr _ _ (A.hconn_arc i s hs)
    hcirc_esc := fun i θ hθ => by
      obtain ⟨x,hx,ht⟩ := A.hcirc_esc i θ hθ
      exact ⟨x,(h x (by rw [hx]; norm_num)).1.trans hx,htr _ _ ht⟩ }

#print axioms w2_swarm_neg_spread_5d
#print axioms w2_swarm_reflect_morse_5d
#print axioms w2_swarm_cancel_input_of_agreement_5d
end Poincare4DModern.Outer
