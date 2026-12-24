import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_58C_LowSweepGenericFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_53B_OutCorSelfTarget4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual separated MA1 AND MB1 core clearance, over all labels,
for a regular full-thickness low sweep with one freely chosen puncture.
No assumption of all-Case-A selection or B graph geometry; the exact
framed attaching neck remains the outstanding geometric issue. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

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

/-- One free disk-puncture can remove all hits with every actual
separated A and B core, including cores extending outside the chart.
The full thickened carrier remains regular, injective, controlled,
and clear of the full fixed-model envelopes at all corners. -/
theorem cdxUltra25_exists_regular_freeSweep_clear_allRound1Cores
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (m : Qv.Q.S.κ) (α : ℝ)
    (Z : Set M) (hZ : IsClosed Z)
    (hClear : Disjoint ((Qv.Q.cornerChart m).chart.scaledEmbed '' cdxUltra25_lowSweepSet α) Z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Euc4, ‖v‖ < ε ∧ ∃ p q : BoundaryS1, ∃ R t : ℝ,
      0 < R ∧ 0 < t ∧ t < 1/8 ∧
      let C := (Qv.Q.cornerChart m).chart
      let A := Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc2) R
      let T := cdxUltra25_freeThickModel A
      let F := cdxUltra25_freeSweepBody C α v t
      let E := F '' T
      (({p} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {q})) ⊆ A ∧
      InjOn F T ∧
      (∀ z ∈ T, ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F z ∧
        Bijective (fderiv ℝ (cdxUltra25_freeSweepCoord C α v t) z)) ∧
      E ⊆ C.imgOpenBall ∧ Disjoint E Z ∧
      (∀ n, Disjoint E (Set.range (sep.M_A1 n).disc.core)) ∧
      (∀ n, Disjoint E (Set.range (sep.M_B1 n).disc.core)) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) E ∧
      HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) E ∧
      (∀ n, Disjoint E ((Qv.Q.cornerChart n).chart.scaledEmbed '' cdxUltra25_lowSweepFixedEnvelope)) := by
  let _ : Countable Qv.Q.S.κ := countable_of_locallyFinite_nonempty Qv.Q.S.whitney_lf
    (fun k => ⟨(Qv.Q.S.whitney k).core ⟨0,mem_closedBall_self zero_le_one⟩,
      (Qv.Q.S.whitney k).range_core_subset ⟨⟨0,mem_closedBall_self zero_le_one⟩,rfl⟩⟩)
  let D (k : Qv.Q.S.κ × Bool) := r2bChildAMOppCap sep k.1 k.2
  let F (k : Qv.Q.S.κ × Bool) := discCoreMap4D (D k).disc
  let B := closedBall (0:Euc2) 1
  have hEq (k : Qv.Q.S.κ × Bool) : F k '' B = Set.range (D k).disc.core := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,(discCoreMap4D_eq_core (D k).disc ⟨u,hu⟩).symm⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u.1,u.2,discCoreMap4D_eq_core (D k).disc u⟩
  have hL : LocallyFinite (fun n : Qv.Q.S.κ =>
      Set.range (sep.M_A1 n).disc.framing ∪ Set.range (sep.M_B1 n).disc.framing) := by
    intro x
    obtain ⟨U,hU,hUF⟩ := extra05E_sep_MA1_lf sep x
    obtain ⟨V,hV,hVF⟩ := extra05E_sep_MB1_lf sep x
    refine ⟨U ∩ V,inter_mem hU hV,(hUF.union hVF).subset ?_⟩
    rintro n ⟨y,hy,hyUV⟩
    rcases hy with h|h
    · exact Or.inl ⟨y,h,hyUV.1⟩
    · exact Or.inr ⟨y,h,hyUV.2⟩
  have hLF : LocallyFinite (fun k : Qv.Q.S.κ × Bool => F k '' B) := by
    intro x
    obtain ⟨U,hU,hfin⟩ := hL x
    refine ⟨U,hU,(hfin.prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset ?_⟩
    rintro ⟨k,b⟩ ⟨y,hy,hU'⟩
    have hF : y ∈ Set.range (D (k,b)).disc.core := by
      rw [← hEq (k,b)]; exact hy
    have hFrame := (D (k,b)).disc.range_core_subset hF
    refine ⟨⟨y,?_,hU'⟩,mem_univ b⟩
    cases b
    · exact Or.inr hFrame
    · exact Or.inl hFrame
  let C := (Qv.Q.cornerChart m).chart
  let E := C.scaledEmbed '' cdxUltra25_lowSweepFixedEnvelope
  have hE : IsClosed E := (cdxUltra25_lowSweepFixedEnvelope_compact.image_of_continuousOn
    ((C.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).mono
      cdxUltra25_lowSweepFixedEnvelope_sub_ball4)).isClosed
  have hEclear : Disjoint (C.scaledEmbed '' cdxUltra25_lowSweepSet α) E :=
    cdxUltra25_corner_lift4_disjoint Qv hFull.cornerChart_imgBall_pairwise_disjoint m m
      ((cdxUltra25_lowSweepSet_sub_ball4 α).trans ball_subset_closedBall)
      cdxUltra25_lowSweepFixedEnvelope_sub_ball4 (cdxUltra25_lowSweep_clear_envelope α)
  obtain ⟨v,hv,p,q,R,t,hR,ht,ht8,hSlices,hI,hReg,hIn,hDisj⟩ :=
    cdxUltra25_exists_regular_freeSweep_clear_smoothFamily C (Qv.Q.cornerChart m).scale_four.le α
      F (fun k => swarmW03_contMDiff_discCoreMap4D (D k).disc) B (isCompact_closedBall _ _) hLF
      (Z ∪ E) (hZ.union hE) (hClear.union_right hEclear) ε hε
  have hBud := cdx25p1_corner_chart_budget_v4 Qv m
    (hIn.trans C.imgOpenBall_subset_imgBall)
  refine ⟨v,hv,p,q,R,t,hR,ht,ht8,hSlices,hI,hReg,hIn,
    hDisj.mono_right (subset_union_left.trans subset_union_left),?_,?_,hBud.1,hBud.2,?_⟩
  · intro n
    apply hDisj.mono_right
    intro y hy
    apply Or.inr
    refine mem_iUnion.mpr ⟨(n,true),?_⟩
    rw [hEq]; exact hy
  · intro n
    apply hDisj.mono_right
    intro y hy
    apply Or.inr
    refine mem_iUnion.mpr ⟨(n,false),?_⟩
    rw [hEq]; exact hy
  · intro n
    by_cases h : m = n
    · subst n
      exact hDisj.mono_right (subset_union_right.trans subset_union_left)
    · exact (hFull.cornerChart_imgBall_pairwise_disjoint h).mono
        (hIn.trans C.imgOpenBall_subset_imgBall)
        ((image_mono cdxUltra25_lowSweepFixedEnvelope_sub_ball4).trans
          ((Qv.Q.cornerChart n).chart.scaledEmbed_subset_imgBall
            (Qv.Q.cornerChart n).scale_four.le))

#print axioms cdxUltra25_exists_regular_freeSweep_clear_allRound1Cores

end Poincare4DModern.Core
