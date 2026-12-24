import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_18_ClosedParObstacleObstruction4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

/-- Continuous nonnegative coordinate defect from the Whitney quarter-plane. -/
def cdx24QuarterDefect (z : Euc4) : ℝ :=
  max 0 (-z 0) + |z 1| + max 0 (-z 2) + |z 3|

lemma cdx24QuarterDefect_continuous : Continuous cdx24QuarterDefect := by
  unfold cdx24QuarterDefect
  have h (i : Fin 4) : Continuous (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (((continuous_const.max (h 0).neg).add (h 1).abs).add
    (continuous_const.max (h 2).neg)).add (h 3).abs

lemma cdx24QuarterDefect_eq_zero_of_mem {z : Euc4} (hz : z ∈ DiffTop.ModelWhitneyQuarter) :
    cdx24QuarterDefect z = 0 := by
  unfold cdx24QuarterDefect
  rw [max_eq_left (neg_nonpos.mpr hz.1), hz.2.1, abs_zero,
    max_eq_left (neg_nonpos.mpr hz.2.2.1), hz.2.2.2, abs_zero]
  norm_num

/-- A compact trimmed shell away from a positive-margin neighborhood of the quarter-plane. -/
def cdx24ModelParFarQuarter (d : ℝ) : Set Euc4 :=
  s24cModelParTorusShell ∩ {z | d ≤ cdx24QuarterDefect z}

lemma cdx24ModelParFarQuarter_isCompact (d : ℝ) :
    IsCompact (cdx24ModelParFarQuarter d) :=
  isCompact_s24cModelParTorusShell.inter_right
    (isClosed_le continuous_const cdx24QuarterDefect_continuous)

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Per-corner trims permit locally variable, strictly positive margins. -/
def cdx24ParFarQuarterUnion (Qv : P1APreparedStage3Output_v5 η P) (d : Qv.Q.S.κ → ℝ) : Set M :=
  ⋃ l, (Qv.Q.cornerChart l).chart.scaledEmbed '' cdx24ModelParFarQuarter (d l)

theorem cdx24_parFarQuarter_sub_shell
    (Qv : P1APreparedStage3Output_v5 η P) (d : Qv.Q.S.κ → ℝ) :
    cdx24ParFarQuarterUnion Qv d ⊆ s24cParTorusShellUnion Qv := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨l, z, hz, rfl⟩
  exact Set.mem_iUnion.mpr ⟨l, z, hz.1, rfl⟩

/-- Unlike the full shell (even with its Whitney points deleted), the positive-margin
trim is a legal predeclared Stage-1 obstacle, without changing the frozen leaf. -/
theorem cdx24_parFarQuarter_admissible
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (d : Qv.Q.S.κ → ℝ) (hd : ∀ l, 0 < d l) :
    IsClosed (cdx24ParFarQuarterUnion Qv d) ∧
    (∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) (cdx24ParFarQuarterUnion Qv d)) ∧
    (∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (cdx24ParFarQuarterUnion Qv d)) := by
  have hsub (m : Qv.Q.S.κ) : (Qv.Q.cornerChart m).chart.scaledEmbed '' cdx24ModelParFarQuarter (d m) ⊆
      Qv.swarmClosedTorusCarrier m :=
    (Set.image_mono Set.inter_subset_left).trans (s24cParTorusShell_sub_carrier Qv hLift m)
  have hball (m : Qv.Q.S.κ) {z : Euc4} (hz : z ∈ cdx24ModelParFarQuarter (d m)) :
      z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2 hz.1))
  refine ⟨?_, ?_, ?_⟩
  · refine (hFull.cornerChart_lf.subset fun m => ?_).isClosed_iUnion fun m => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
        ⟨z, hball m hz, rfl⟩
    · exact ((cdx24ModelParFarQuarter_isCompact (d m)).image_of_continuousOn
        ((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le
          |>.mono fun _ hz => hball m hz)).isClosed
  · intro k
    refine disjoint_iUnion_right.mpr fun m => ?_
    by_cases hkm : k = m
    · subst m
      rw [Set.disjoint_left]
      rintro x hxW ⟨z, hz, rfl⟩
      have hcar := hsub k ⟨z, hz, rfl⟩
      obtain ⟨w, ⟨hwQ, hw4⟩, hwEq⟩ := Qv.body_own_whitney_model k ⟨hxW, hcar⟩
      have hzw := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
        hw4 (hball k hz) hwEq
      rw [hzw] at hwQ
      have hzero := cdx24QuarterDefect_eq_zero_of_mem hwQ
      exact (not_le_of_gt (hd k)) (hzero ▸ hz.2)
    · exact (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m k (Ne.symm hkm)).symm.mono_right (hsub m)
  · intro k
    exact disjoint_iUnion_right.mpr fun m =>
      (Qv.swarm_closed_torus_carrier_collar_clear m k).symm.mono_right (hsub m)

/-- With the trimmed shell included in the initial obstacle, the full closed local-fill
ball avoids this part of the shell for every admissible handoff. -/
theorem cdx24_localFill_disj_farQuarter_of_clear
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : P1AStage4Stage1Clear ε Z S1)
    (d : Qv.Q.S.κ → ℝ) (hsub : cdx24ParFarQuarterUnion Qv d ⊆ Z)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hn : ¬ S1.isParTorus l j) :
    Disjoint (s24cPunctureClosedBall S1 l j) (cdx24ParFarQuarterUnion Qv d) := by
  have hEx := hClear.2.2.2.1 l j
  cases hk : S1.kind l j with
  | parallelTorus => exact False.elim (hn (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
  | localFill =>
    rw [hk] at hEx
    exact hEx.1.mono_right (hsub.trans (Set.subset_union_left.trans Set.subset_union_left))

/-- The retained bases also avoid the admissible trimmed shell. -/
theorem cdx24_retainedBase_disj_farQuarter_of_clear
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : P1AStage4Stage1Clear ε Z S1)
    (d : Qv.Q.S.κ → ℝ) (hsub : cdx24ParFarQuarterUnion Qv d ⊆ Z)
    (l : Qv.Q.S.κ) :
    Disjoint (S1.B.swarmRetainedBase S1.ρ l) (cdx24ParFarQuarterUnion Qv d) :=
  (hClear.2.2.2.2.1 l).mono_right hsub

end
#print axioms cdx24QuarterDefect_continuous
#print axioms cdx24QuarterDefect_eq_zero_of_mem
#print axioms cdx24ModelParFarQuarter_isCompact
#print axioms cdx24_parFarQuarter_sub_shell
#print axioms cdx24_parFarQuarter_admissible
#print axioms cdx24_localFill_disj_farQuarter_of_clear
#print axioms cdx24_retainedBase_disj_farQuarter_of_clear
end Poincare4DModern.Core
