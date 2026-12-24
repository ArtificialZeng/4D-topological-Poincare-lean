import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_59C_AllRound1CoresFreeSweep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Strengthened geometric clearance for the actual B-side low sweep:
the entire outer half of the round-one B framing, the actual outward
round-one A framing's outer half, and the original puncture framing
are avoided. In particular these positive-dimensional protected
regions do not have to be deleted by enlarging the free puncture. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- A radial box containing the full B outer frame is strictly inside
the low meridional circle. -/
theorem cdxUltra25_lowSweep_clear_radialBox (α : ℝ) :
    Disjoint (cdxUltra25_lowSweepSet α)
      {z | (15/16 : ℝ) ≤ ‖euc4FstCLM z‖ ∧
        ‖euc4FstCLM z‖ ≤ 17/16 ∧
        (7/16 : ℝ) ≤ ‖euc4SndCLM z‖ ∧
        ‖euc4SndCLM z‖ ≤ 17/16} := by
  rw [Set.disjoint_left]
  rintro _ ⟨p,hp,rfl⟩ ⟨h1,h2,h3,h4⟩
  have hp1 := mem_sphere_zero_iff_norm.mp hp.1
  have hp2 := mem_sphere_zero_iff_norm.mp hp.2
  have h := cdxUltra25_lowSweep_norms α p hp1 hp2
  have hc (i : Fin 2) : (63/64 : ℝ) ≤ outCorT1Center α i ∧ outCorT1Center α i ≤ 65/64 := by
    have hh := abs_le.mp (Real.abs_sin_le_one α)
    fin_cases i <;> simp [outCorT1Center] <;> constructor <;> linarith
  have hsq : p.2 0 ^ 2 + p.2 1 ^ 2 = 1 := by
    have hh := EuclideanSpace.norm_sq_eq p.2
    rw [hp2,Fin.sum_univ_two] at hh
    simp only [Real.norm_eq_abs,sq_abs,one_pow] at hh
    linarith
  have ha : |(3/4 : ℝ) * p.2 0| ≤ 5/64 := by
    rw [abs_le]
    constructor <;> linarith [(hc 0).1,(hc 0).2,h.1]
  have hb : |(3/4 : ℝ) * p.2 1| ≤ 37/64 := by
    rw [abs_le]
    constructor <;> linarith [(hc 1).1,(hc 1).2,h.2]
  have ha' := mul_nonneg (sub_nonneg.mpr ha)
    (show 0 ≤ 5/64 + |(3/4 : ℝ) * p.2 0| by positivity)
  have hb' := mul_nonneg (sub_nonneg.mpr hb)
    (show 0 ≤ 37/64 + |(3/4 : ℝ) * p.2 1| by positivity)
  nlinarith [sq_abs ((3/4 : ℝ) * p.2 0),sq_abs ((3/4 : ℝ) * p.2 1)]

/-- Not only the zero-normal slab: every full normal fiber above the
outer half of the raw B-cap is avoided, without any deletion. -/
theorem cdxUltra25_lowSweep_clear_BOuterFrame (α : ℝ) :
    Disjoint (cdxUltra25_lowSweepSet α)
      (swarmModelMeridianB.framing '' {p : StandardHandle | (1/2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
  apply (cdxUltra25_lowSweep_clear_radialBox α).mono_right
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨h1,h2⟩ := SwarmV5Geom.swarmModelMeridianB_norms p
  have hc := abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))
  have hs := abs_le.mp (Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8))
  have hp1 := mem_closedBall_zero_iff.mp p.1.2
  have hp0 := norm_nonneg (p.1 : Euc2)
  have hlo : (31/32 : ℝ) ≤ 1 - (Real.cos ((p.2 : Euc 2) 1 / 8) -
       Real.sin ((p.2 : Euc 2) 1 / 8))/64 := by linarith [hc.2,hs.1]
  have hhi : 1 - (Real.cos ((p.2 : Euc 2) 1 / 8) -
       Real.sin ((p.2 : Euc 2) 1 / 8))/64 ≤ (33/32 : ℝ) := by linarith [hc.1,hs.2]
  refine ⟨?_,?_,?_,?_⟩
  · linarith [hc.2,hs.2]
  · linarith [hc.1,hs.1]
  · have hmul := mul_le_mul hlo hp (by norm_num : (0:ℝ) ≤ 1/2)
      (by linarith : 0 ≤ 1 - (Real.cos ((p.2 : Euc 2) 1 / 8) -
       Real.sin ((p.2 : Euc 2) 1 / 8))/64)
    linarith
  · have hmul := mul_le_mul hhi hp1 hp0 (by norm_num : (0:ℝ) ≤ 33/32)
    linarith

/-- Original puncture framing is contained in the radial envelope
used by the already-certified free sweep. -/
theorem cdxUltra25_lowSweep_envelope_contains_puncture :
    Set.range swarmModelPuncture.framing ⊆ cdxUltra25_lowSweepFixedEnvelope := by
  rintro _ ⟨p,rfl⟩
  obtain ⟨h1,h2,_⟩ := SwarmV5Geom.swarmModelPuncture_norms_and_dir p
  have hq := mem_closedBall_zero_iff.mp p.2.2
  have hsq := EuclideanSpace.norm_sq_eq (p.2 : Euc2)
  rw [Fin.sum_univ_two] at hsq
  simp only [Real.norm_eq_abs,sq_abs] at hsq
  have hrad : cdxUltra25_radialSq (swarmModelPuncture.framing p) ≤ 1 := by
    unfold cdxUltra25_radialSq
    rw [h1,h2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 1 + ‖(p.2 : Euc2)‖ by positivity)]
  have hsplit := v0_euc4_norm_sq_split (swarmModelPuncture.framing p)
  rw [h1,h2] at hsplit
  have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) 0).trans hq)
  have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) 1).trans hq)
  have hball : swarmModelPuncture.framing p ∈ closedBall (0:Euc4) 2 := by
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg (swarmModelPuncture.framing p)]
  exact Or.inl (Or.inl ⟨hball,hrad⟩)

/-- The sweep is entirely on the negative side of the actual outward
A frame. This is independent of the positive outward displacement. -/
theorem cdxUltra25_lowSweep_clear_outA (α : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1/128) :
    Disjoint (cdxUltra25_lowSweepSet α) (Set.range fun p : StandardHandle =>
      spOutA_ext ε (handleToEuc4 (spOutA_qThin p))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq⟩
  have hcen : (63/64 : ℝ) ≤ outCorT1Center α 1 := by
    have hh := abs_le.mp (Real.abs_sin_le_one α)
    simp [outCorT1Center]
    linarith
  have hp2 := mem_sphere_zero_iff_norm.mp hp.2
  have hcoord := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2 1).trans hp2.le)
  have hneg : cdxUltra25_lowSweep α p 2 < 0 := by
    change ((euc2ProdToEuc4 _) : Euc4) 2 < 0
    simp [euc2ProdToEuc4,torusAntiE0]
    linarith [hcoord.1]
  rw [← hq] at hneg
  exact (not_lt_of_gt (spOutA_ext_snd_pos hε hε' (spOutA_qThin q)).1) hneg

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- Closed obstacle consisting of actual full round-one outer frames
and the original torus puncture framings. -/
def cdxUltra25_round1OuterFrameObs
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) : Set M :=
  ⋃ n, ((sep.M_A1 n).disc.framing '' {p : StandardHandle | (1/2 : ℝ) ≤ ‖(p.1 : Euc2)‖}) ∪
    ((sep.M_B1 n).disc.framing '' {p : StandardHandle | (1/2 : ℝ) ≤ ‖(p.1 : Euc2)‖}) ∪
    Set.range (Qv.Q.torusPuncture n).framing

theorem cdxUltra25_round1OuterFrameObs_closed
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    IsClosed (cdxUltra25_round1OuterFrameObs sep) := by
  have hP : LocallyFinite fun n => Set.range (Qv.Q.torusPuncture n).framing := by
    apply hFull.cornerChart_lf.subset
    rintro n _ ⟨p,rfl⟩
    rw [hLift.puncture_framing_eq n p]
    exact (Qv.Q.cornerChart n).chart.scaledEmbed_subset_imgBall
      (Qv.Q.cornerChart n).scale_four.le
      ⟨_,cdxUltra25_lowSweepFixedEnvelope_sub_ball4
        (cdxUltra25_lowSweep_envelope_contains_puncture ⟨p,rfl⟩),rfl⟩
  have hLF : LocallyFinite fun n => (Set.range (sep.M_A1 n).disc.framing ∪
       Set.range (sep.M_B1 n).disc.framing) ∪ Set.range (Qv.Q.torusPuncture n).framing :=
    by
      intro x
      obtain ⟨U,hU,hUF⟩ := extra05E_sep_MA1_lf sep x
      obtain ⟨V,hV,hVF⟩ := extra05E_sep_MB1_lf sep x
      obtain ⟨W,hW,hWF⟩ := hP x
      refine ⟨U ∩ V ∩ W,inter_mem (inter_mem hU hV) hW,
        ((hUF.union hVF).union hWF).subset ?_⟩
      rintro n ⟨z,hz,hzUV⟩
      rcases hz with (hA|hB)|hC
      · exact Or.inl (Or.inl ⟨z,hA,hzUV.1.1⟩)
      · exact Or.inl (Or.inr ⟨z,hB,hzUV.1.2⟩)
      · exact Or.inr ⟨z,hC,hzUV.2⟩
  have hC : IsCompact {p : StandardHandle | (1/2 : ℝ) ≤ ‖(p.1 : Euc2)‖} :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  exact (hLF.subset fun n => union_subset_union
    (union_subset_union (image_subset_range _ _) (image_subset_range _ _)) Subset.rfl).isClosed_iUnion
      fun n => ((hC.image (sep.M_A1 n).disc.framing.continuous).isClosed.union
        (hC.image (sep.M_B1 n).disc.framing.continuous).isClosed).union
        (isCompact_range (Qv.Q.torusPuncture n).framing.continuous).isClosed

/-- Full actual outer-frame avoidance holds directly for every legal
separator, before any translation, without assuming any absence of B–B
intersections in the parallel caps or of hits with the inner M_B cores. -/
theorem cdxUltra25_lowSweep_clear_round1OuterFrames
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (m : Qv.Q.S.κ) (α : ℝ) :
    Disjoint ((Qv.Q.cornerChart m).chart.scaledEmbed '' cdxUltra25_lowSweepSet α)
      (cdxUltra25_round1OuterFrameObs sep) := by
  refine Set.disjoint_iUnion_right.mpr fun n => ?_
  have hS := (cdxUltra25_lowSweepSet_sub_ball4 α).trans Metric.ball_subset_closedBall
  have hε := outCaps.toF3S2.epsA_pos n
  have hε' : outCaps.toF3S2.epsA n ≤ 1/128 := (outCaps.toF3S2.epsA_le n).trans (by norm_num)
  have hA : Disjoint ((Qv.Q.cornerChart m).chart.scaledEmbed '' cdxUltra25_lowSweepSet α)
      ((sep.M_A1 n).disc.framing '' {p : StandardHandle | (1/2 : ℝ) ≤ ‖(p.1 : Euc2)‖}) := by
    have hZ : (Set.range fun p : StandardHandle =>
        spOutA_ext (outCaps.toF3S2.epsA n) (handleToEuc4 (spOutA_qThin p))) ⊆
        closedBall (0:Euc4) 4 := by
      rintro _ ⟨p,rfl⟩
      exact ball_subset_closedBall (ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)
        (spOutA_ext_mem_ball2 hε hε' (spOutA_qThin p)))
    apply (cdxUltra25_corner_lift4_disjoint Qv hFull.cornerChart_imgBall_pairwise_disjoint m n
      hS hZ (cdxUltra25_lowSweep_clear_outA α hε hε')).mono_right
    rintro _ ⟨p,hp,rfl⟩
    rw [sep.hMA1_collar n p hp,outCaps.toF3S2.capA_outer_framing_eq n p hp]
    exact ⟨_,⟨p,rfl⟩,rfl⟩
  have hB : Disjoint ((Qv.Q.cornerChart m).chart.scaledEmbed '' cdxUltra25_lowSweepSet α)
      ((sep.M_B1 n).disc.framing '' {p : StandardHandle | (1/2 : ℝ) ≤ ‖(p.1 : Euc2)‖}) := by
    have hZ : (swarmModelMeridianB.framing '' {p : StandardHandle | (1/2 : ℝ) ≤ ‖(p.1 : Euc2)‖}) ⊆
        closedBall (0:Euc4) 4 := by
      rintro _ ⟨p,_,rfl⟩
      exact ball_subset_closedBall (ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p,rfl⟩))
    apply (cdxUltra25_corner_lift4_disjoint Qv hFull.cornerChart_imgBall_pairwise_disjoint m n
      hS hZ (cdxUltra25_lowSweep_clear_BOuterFrame α)).mono_right
    rintro _ ⟨p,hp,rfl⟩
    rw [sep.validMB1.hCollar n p hp]
    exact ⟨_,⟨p,hp,rfl⟩,rfl⟩
  have hP : Disjoint ((Qv.Q.cornerChart m).chart.scaledEmbed '' cdxUltra25_lowSweepSet α)
      (Set.range (Qv.Q.torusPuncture n).framing) := by
    apply (cdxUltra25_corner_lift4_disjoint Qv hFull.cornerChart_imgBall_pairwise_disjoint m n
      hS cdxUltra25_lowSweepFixedEnvelope_sub_ball4 (cdxUltra25_lowSweep_clear_envelope α)).mono_right
    rintro _ ⟨p,rfl⟩
    rw [hLift.puncture_framing_eq n p]
    exact ⟨_,cdxUltra25_lowSweep_envelope_contains_puncture ⟨p,rfl⟩,rfl⟩
  exact (hA.union_right hB).union_right hP

end Actual
#print axioms cdxUltra25_lowSweep_clear_radialBox
#print axioms cdxUltra25_lowSweep_clear_BOuterFrame
#print axioms cdxUltra25_lowSweep_envelope_contains_puncture
#print axioms cdxUltra25_lowSweep_clear_outA
#print axioms cdxUltra25_round1OuterFrameObs_closed
#print axioms cdxUltra25_lowSweep_clear_round1OuterFrames
end Poincare4DModern.Core
