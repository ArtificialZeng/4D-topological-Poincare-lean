import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05H_TwistedLegs

set_option maxSynthPendingDepth 3

noncomputable section


/-! Directed original input transits at the actual twist sections. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5
open private neg_vf_lieDeriv_neg_5d from Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_BoundedSpreadExtAndFlow5D
open private isCriticalPt_and_isMorse_affine_5d from Submission.P4D.Poincare4DModern.Outer.WallTrappedSelfIndex5D

/-- Height reflection and negation preserve the ascent derivative. -/
theorem w2_swarm_reflect_lie_5d
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F)
    (X : SmoothVectorField 5 M) (c : ℝ) (x : M) :
    X.neg.lieDeriv (fun z => c-F z) x = X.lieDeriv F x := by
  have hs : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ (fun z => c-F z) := contMDiff_const.sub hF
  have he : mfderivReal 5 (fun z => c-F z) x = mfderivReal 5 (fun z => -F z) x := by
    ext v
    rw [mfderivReal_eq_localRep ((hs x).mdifferentiableAt (by simp)),
      mfderivReal_eq_localRep ((hF.neg x).mdifferentiableAt (by simp))]
    have hloc : localRep 5 (fun z => c-F z) x = fun y => localRep 5 (fun z => -F z) x y + c := by
      funext y
      simp [localRep]
      ring
    rw [hloc,fderiv_add_const]
  unfold SmoothVectorField.lieDeriv
  rw [he]
  exact neg_vf_lieDeriv_neg_5d X hF x

/-- Reflecting a smooth function preserves exactly its critical set. -/
theorem w2_swarm_reflect_crit_5d
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F) (c : ℝ) (x : M) :
    IsCriticalPt 5 (fun z => c-F z) x ↔ IsCriticalPt 5 F x := by
  have he : (fun z => c-F z) = fun z => (-1:ℝ)*F z+c := by funext z; ring
  rw [he]
  exact (isCriticalPt_and_isMorse_affine_5d hF (a := -1) (b := c) (by norm_num)).1 x

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}

/-- The crossing vector starts strictly below both twist bands in its
directed height coordinate. -/
theorem w2_swarm_original_cross_start_bound_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Dg : W2DirectedMorseData5D S) (p : CappedInterior U)
    (B : W2SwarmBeltCircleData5D S Dg p)
    (s : ℝ) (hs : s ∈ Set.Icc (-B.δ_keep) B.δ_keep) :
    1 < Dg.F_self (B.φ.symm (w2TradeCrossVec B.d_arc B.v s)).1 ∧
      Dg.F_self (B.φ.symm (w2TradeCrossVec B.d_arc B.v s)).1 < 2.28 := by
  have habs : |s| ≤ B.d_arc := by
    have hd := B.hδk_le.trans (min_le_left _ _)
    rw [abs_le]
    exact ⟨by linarith [hs.1,B.hd_pos],by linarith [hs.2,B.hd_pos]⟩
  have hnorm : w2TradeCrossVec B.d_arc B.v s ∈ Metric.closedBall 0 B.R_ball := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (w2_trade_cross_vec_norm B.d_arc B.hd_pos B.v B.hv_norm s habs).trans (by linarith [B.hdR,B.hd_pos])
  rw [B.hR_F _ hnorm,w2_trade_cross_vec_quad B.d_arc B.v B.hv_norm s]
  have hb : 0 < B.R_ball := by linarith [B.hdR,B.hd_pos]
  have hp := mul_nonneg (sub_nonneg.mpr B.hdR) (show 0 ≤ B.R_ball+4*B.d_arc by linarith [B.hd_pos])
  exact ⟨by nlinarith [sq_pos_of_pos B.hd_pos],by nlinarith [B.ha_gt,B.hR_a]⟩

/-- The original self-indexed, extremum-free source supplies both
critical-free lower directed strips and their compact radial slabs. -/
theorem w2_swarm_original_directed_escape_inputs_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hSame : W2SameLevel S.toBoundedSpread) (hNo : W2No05 S.toBoundedSpread) :
    (∀ b s, (0.40:ℝ) ≤ b → b < 1 → IsCompact
       {z : CappedInterior U | 0.40 ≤ S.F_self z.1 ∧ S.F_self z.1 ≤ b ∧ S.r_sm z.1 ≤ s}) ∧
    (∀ b s, (0.40:ℝ) ≤ b → b < 1 → IsCompact
       {z : CappedInterior U | 0.40 ≤ 5-S.F_self z.1 ∧ 5-S.F_self z.1 ≤ b ∧ S.r_sm z.1 ≤ s}) ∧
    (∀ z : CappedInterior U, 0.40 ≤ S.F_self z.1 → S.F_self z.1 < 1 →
      ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) z) ∧
    (∀ z : CappedInterior U, 0.40 ≤ 5-S.F_self z.1 → 5-S.F_self z.1 < 1 →
      ¬ IsCriticalPt 5 ((W2DirectedMorseData5D.reverse S).F_self ∘ Subtype.val) z) := by
  obtain ⟨hLo,hHi⟩ := w2_swarm_both_compact_cancellation_slabs_5d S S.F_self_smooth_int.continuous
    (fun x _ => rfl)
  refine ⟨fun b s _ hb => hLo 0.40 b s (by norm_num) (by linarith),fun b s _ hb => hHi 0.40 b s (by norm_num) (by linarith),?_,?_⟩
  · intro z _ hlt hc
    have h := hSame z hc
    have hn := hNo z hc
    change S.F_self z.1 = ((S.critIdx z).1:ℝ) at h
    change (S.critIdx z).1 ≠ 0 ∧ (S.critIdx z).1 ≠ 5 at hn
    have hIdx : (1:ℝ) ≤ ((S.critIdx z).1:ℝ) := by exact_mod_cast (show 1 ≤ (S.critIdx z).1 by omega)
    linarith
  · intro z _ hlt hc
    have hc' := (w2_reverse_crit_iff S z).mp hc
    have h := hSame z hc'
    have hn := hNo z hc'
    change S.F_self z.1 = ((S.critIdx z).1:ℝ) at h
    change (S.critIdx z).1 ≠ 0 ∧ (S.critIdx z).1 ≠ 5 at hn
    have hIdx : ((S.critIdx z).1:ℝ) ≤ 4 := by exact_mod_cast (show (S.critIdx z).1 ≤ 4 by omega)
    linarith

#print axioms w2_swarm_reflect_lie_5d
#print axioms w2_swarm_reflect_crit_5d
#print axioms w2_swarm_original_cross_start_bound_5d
#print axioms w2_swarm_original_directed_escape_inputs_5d
end Poincare4DModern.Outer
