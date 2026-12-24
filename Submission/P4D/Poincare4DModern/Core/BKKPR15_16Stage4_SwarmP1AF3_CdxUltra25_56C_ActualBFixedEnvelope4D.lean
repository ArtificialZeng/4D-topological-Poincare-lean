import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_55C_ActualBPuncturedSweep4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00B1_LocalPush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The low-sweep detour can keep a compact common envelope of every
canonical parallel torus (all permitted parameters), both full prepared
attaching walls, fixed neck/slabs and crescents, and raw model A frames
clear while puncturing all intersections with an arbitrary actual B cap.
The target seam and clearance of additional actual carriers are separate. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdxUltra25_lowSweepFixedEnvelope : Set Euc4 :=
  (closedBall (0:Euc4) 2 ∩ {z | cdxUltra25_radialSq z ≤ 1}) ∪
    v0ModelNeckAndSlab ∪ Set.range swarmModelMeridianA.framing

theorem cdxUltra25_lowSweepFixedEnvelope_compact :
    IsCompact cdxUltra25_lowSweepFixedEnvelope := by
  have hC : Continuous cdxUltra25_radialSq := by
    unfold cdxUltra25_radialSq
    fun_prop
  exact (((isCompact_closedBall (0:Euc4) 2).inter_right
    (isClosed_le hC continuous_const)).union s31s_v0ModelNeckAndSlab_isCompact).union
    (isCompact_range swarmModelMeridianA.framing.continuous)

theorem cdxUltra25_lowSweepFixedEnvelope_sub_ball4 :
    cdxUltra25_lowSweepFixedEnvelope ⊆ closedBall (0:Euc4) 4 := by
  intro z hz
  rcases hz with ((h|h)|h)
  · exact closedBall_subset_closedBall (by norm_num : (2:ℝ) ≤ 4) h.1
  · exact ball_subset_closedBall (ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)
      (v0ModelNeckAndSlab_subset_ball2 h))
  · exact ball_subset_closedBall (ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)
      (swarmModelMeridianA_framing_subset_ball2 h))

theorem cdxUltra25_lowSweep_clear_envelope (α : ℝ) :
    Disjoint (cdxUltra25_lowSweepSet α) cdxUltra25_lowSweepFixedEnvelope := by
  rw [Set.disjoint_left]
  rintro _ ⟨p,hp,rfl⟩ hZ
  have h1 := mem_sphere_zero_iff_norm.mp hp.1
  have h2 := mem_sphere_zero_iff_norm.mp hp.2
  have hFix := cdxUltra25_lowSweep_clear_fixedModel α p h1 h2 false
    (a := 0) (ρ := 1/32) (by norm_num) (by norm_num) le_rfl
  rcases hZ with ((h|h)|h)
  · exact not_le_of_gt (cdxUltra25_lowSweep_radialExterior α p h1 h2) h.2
  · exact hFix.2.2.2.1 h
  · exact hFix.2.2.2.2.2.1 h

theorem cdxUltra25_envelope_contains_original :
    swarmModelStage.toThickened.thickening ⊆ cdxUltra25_lowSweepFixedEnvelope :=
  fun _ hz => Or.inl (Or.inl ⟨ball_subset_closedBall (swarmModelStage_thickening_subset_ball2 hz),
    cdxUltra25_originalTorus_radialSq hz⟩)

theorem cdxUltra25_envelope_contains_par (sgn : Bool) {a ρ : ℝ}
    (ha : |a| ≤ 1/16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/32) :
    swarmParTorusMap sgn a ρ '' swarmFullThickTorus4D ⊆ cdxUltra25_lowSweepFixedEnvelope := by
  rintro _ ⟨z,hz,rfl⟩
  exact Or.inl (Or.inl ⟨ball_subset_closedBall (swarmParTorusMap_mem_ball2 sgn ha hρ0 hρ hz),
    cdxUltra25_parTorus_radialSq sgn ha hρ0 hρ ⟨z,hz,rfl⟩⟩)

theorem cdxUltra25_envelope_contains_crescent :
    v0ModelArchedCrescent ⊆ cdxUltra25_lowSweepFixedEnvelope :=
  fun _ hz => Or.inl (Or.inl ⟨ball_subset_closedBall
    (v0ModelArchedCrescent_bounds hz).2.2.2.2.2.1, outCor_archedCrescent_radialSq_le_one hz⟩)

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)

theorem cdxUltra25_liftedEnvelope_clearances
    (hLift : SwarmCliffordModelLiftEq_v5 Qv) (U : Set M)
    (hU : ∀ n, Disjoint U ((Qv.Q.cornerChart n).chart.scaledEmbed '' cdxUltra25_lowSweepFixedEnvelope)) :
    (∀ n, Disjoint U (Qv.Q.transverseSurface n).body.thickening) ∧
    (∀ n, Disjoint U (Set.range (preparedCapBoundary (Qv.Q.transverseSurface n) (extra05_capAIdx Qv n)).map)) ∧
    (∀ n, Disjoint U (Set.range (preparedCapBoundary (Qv.Q.transverseSurface n) (extra05_capBIdx Qv n)).map)) ∧
    (∀ n (sgn : Bool) {a ρ : ℝ} (ha : |a| ≤ 1/16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/32),
      Disjoint U ((SwarmV5.swarmLiftParTorus Qv hLift n sgn ha hρ0 hρ).torusMap '' swarmFullThickTorus4D)) ∧
    (∀ n, Disjoint U (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv n)) ∧
    (∀ n, Disjoint U ((Qv.Q.cornerChart n).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
    (∀ n, Disjoint U ((Qv.Q.cornerChart n).chart.scaledEmbed '' Set.range swarmModelMeridianA.framing)) := by
  have hBody (n : Qv.Q.S.κ) : Disjoint U (Qv.Q.transverseSurface n).body.thickening := by
    rw [hLift.body_thickening_eq n]
    exact (hU n).mono_right (image_mono cdxUltra25_envelope_contains_original)
  refine ⟨hBody,fun n => (hBody n).mono_right ((Qv.Q.transverseSurface n).body.basisA_subset _),
    fun n => (hBody n).mono_right ((Qv.Q.transverseSurface n).body.basisB_subset _),?_,?_,?_,?_⟩
  · intro n sgn a ρ ha hρ0 hρ
    apply (hU n).mono_right
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,cdxUltra25_envelope_contains_par sgn ha hρ0 hρ ⟨z,hz,rfl⟩,rfl⟩
  · intro n
    apply (hU n).mono_right
    rintro _ (⟨u,hu,rfl⟩ | ⟨w,hw,rfl⟩)
    · exact ⟨_,Or.inl (Or.inr (Or.inl ⟨u,hu,rfl⟩)),rfl⟩
    · exact ⟨w,Or.inl (Or.inr (Or.inr hw)),rfl⟩
  · intro n
    exact (hU n).mono_right (image_mono cdxUltra25_envelope_contains_crescent)
  · intro n
    exact (hU n).mono_right (image_mono subset_union_right)

/-- There is a controlled positive-radius neighborhood of a free
punctured low torus avoiding the actual smooth B core, an arbitrary
additional closed obstacle already clear of the original whole sweep,
and the common lifted fixed-model envelope at every corner. -/
theorem cdxUltra25_exists_actualB_puncturedSweep_fixed_envelopes
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (m : Qv.Q.S.κ) (α : ℝ)
    (C_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)))
    (Z : Set M) (hZ : IsClosed Z)
    (hClear : Disjoint ((Qv.Q.cornerChart m).chart.scaledEmbed '' cdxUltra25_lowSweepSet α) Z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Euc4, ‖v‖ < ε ∧ ∃ p q : BoundaryS1, ∃ R δ : ℝ,
      0 < R ∧ 0 < δ ∧
      (∀ z ∈ cdxUltra25_lowSweepSet α,
        (Qv.Q.cornerChart m).chart.scaledAffine z+v ∈ (Qv.Q.cornerChart m).chart.e.target) ∧
      let f := cdxUltra25_translatedLowSweepParam (Qv.Q.cornerChart m).chart α v
      let A := Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc2) R
      let U := Metric.thickening δ (f '' A)
      Injective f ∧ Continuous f ∧ IsCompact (f '' A) ∧
      (({p} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {q})) ⊆ A ∧
      U ⊆ (Qv.Q.cornerChart m).chart.imgOpenBall ∧
      Disjoint U (Z ∪ Set.range C_B.disc.core) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) U ∧
      HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) U ∧
      (∀ n, Disjoint U ((Qv.Q.cornerChart n).chart.scaledEmbed '' cdxUltra25_lowSweepFixedEnvelope)) := by
  let C := (Qv.Q.cornerChart m).chart
  let E := C.scaledEmbed '' cdxUltra25_lowSweepFixedEnvelope
  have hE : IsClosed E :=
    (cdxUltra25_lowSweepFixedEnvelope_compact.image_of_continuousOn
      ((C.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).mono
        cdxUltra25_lowSweepFixedEnvelope_sub_ball4)).isClosed
  have hEclear : Disjoint (C.scaledEmbed '' cdxUltra25_lowSweepSet α) E :=
    cdxUltra25_corner_lift4_disjoint Qv hCorner_pw m m
      ((cdxUltra25_lowSweepSet_sub_ball4 α).trans ball_subset_closedBall)
      cdxUltra25_lowSweepFixedEnvelope_sub_ball4 (cdxUltra25_lowSweep_clear_envelope α)
  obtain ⟨v,hv,p,q,R,δ,hR,hδ,hT,hi,hcont,hCmp,hSl,hIn,hDisj,hBud1,hBud2⟩ :=
    cdxUltra25_exists_puncturedLowSweep_clear_actualB Qv m α C_B (Z ∪ E)
      (hZ.union hE) (hClear.union_right hEclear) ε hε
  refine ⟨v,hv,p,q,R,δ,hR,hδ,hT,hi,hcont,hCmp,hSl,hIn,hDisj.mono_right ?_,hBud1,hBud2,?_⟩
  · exact union_subset_union subset_union_left Subset.rfl
  · intro n
    by_cases hn : m = n
    · subst n
      exact hDisj.mono_right (subset_union_right.trans subset_union_left)
    · exact (hCorner_pw hn).mono (hIn.trans C.imgOpenBall_subset_imgBall)
        ((image_mono cdxUltra25_lowSweepFixedEnvelope_sub_ball4).trans
          ((Qv.Q.cornerChart n).chart.scaledEmbed_subset_imgBall
            (Qv.Q.cornerChart n).scale_four.le))

end Actual
#print axioms cdxUltra25_lowSweepFixedEnvelope_compact
#print axioms cdxUltra25_lowSweepFixedEnvelope_sub_ball4
#print axioms cdxUltra25_lowSweep_clear_envelope
#print axioms cdxUltra25_envelope_contains_original
#print axioms cdxUltra25_envelope_contains_par
#print axioms cdxUltra25_envelope_contains_crescent
#print axioms cdxUltra25_liftedEnvelope_clearances
#print axioms cdxUltra25_exists_actualB_puncturedSweep_fixed_envelopes
end Poincare4DModern.Core
