import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_22_SelectedHandoffExactOutput4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

lemma cdx24QuarterDefect_nonneg (z : Euc4) : 0 ≤ cdx24QuarterDefect z := by
  unfold cdx24QuarterDefect
  positivity

lemma cdx24QuarterDefect_eq_zero_iff (z : Euc4) :
    cdx24QuarterDefect z = 0 ↔ z ∈ DiffTop.ModelWhitneyQuarter := by
  refine ⟨?_, cdx24QuarterDefect_eq_zero_of_mem⟩
  intro h
  unfold cdx24QuarterDefect at h
  have h0 : 0 ≤ max 0 (-z 0) := le_max_left _ _
  have h2 : 0 ≤ max 0 (-z 2) := le_max_left _ _
  have ha := abs_nonneg (z 1)
  have hb := abs_nonneg (z 3)
  change 0 ≤ z 0 ∧ z 1 = 0 ∧ 0 ≤ z 2 ∧ z 3 = 0
  refine ⟨?_, abs_eq_zero.mp (by linarith), ?_, abs_eq_zero.mp (by linarith)⟩
  · linarith [le_max_right (0 : ℝ) (-z 0)]
  · linarith [le_max_right (0 : ℝ) (-z 2)]

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- An arbitrary closed set disjoint from the Whitney cores has a uniform positive
quarter-defect at every shell intersection in each corner. The margin applies to
the entire closed set, not merely to one point or one compact cap. -/
theorem cdx24_closed_whitney_clear_has_shell_margin
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {Z : Set M} (hZ : IsClosed Z)
    (hW : ∀ l, Disjoint (Set.range (Qv.Q.S.whitney l).core) Z) :
    ∃ d : Qv.Q.S.κ → ℝ, (∀ l, 0 < d l) ∧
      ∀ l z, z ∈ s24cModelParTorusShell →
        (Qv.Q.cornerChart l).chart.scaledEmbed z ∈ Z → d l ≤ cdx24QuarterDefect z := by
  have hOne (l : Qv.Q.S.κ) :
      ∃ d : ℝ, 0 < d ∧ ∀ z ∈ s24cModelParTorusShell,
        (Qv.Q.cornerChart l).chart.scaledEmbed z ∈ Z → d ≤ cdx24QuarterDefect z := by
    let C := (Qv.Q.cornerChart l).chart
    let A := s24cModelParTorusShell ∩ C.scaledEmbed ⁻¹' Z
    have hC : ContinuousOn C.scaledEmbed s24cModelParTorusShell :=
      (C.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono
        (fun z hz => Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (s24cModelParTorusShell_subset_ball2 hz)))
    have hAc : IsCompact A :=
      isCompact_s24cModelParTorusShell.of_isClosed_subset
        (hC.preimage_isClosed_of_isClosed isCompact_s24cModelParTorusShell.isClosed hZ) Set.inter_subset_left
    -- Compactness follows because the preimage is a closed subset of the model shell.
    have hpos : ∀ z ∈ A, 0 < cdx24QuarterDefect z := by
      intro z hz
      refine lt_of_le_of_ne (cdx24QuarterDefect_nonneg z) ?_
      intro heq
      exact Set.disjoint_left.mp (hW l)
        (v5geom_whitney_covers_modelQuarter_in_thickening Qv hLift l hz.1.1
          ((cdx24QuarterDefect_eq_zero_iff z).mp heq.symm)) hz.2
    by_cases hne : A.Nonempty
    · obtain ⟨z, hz, hmin⟩ := hAc.exists_isMinOn hne cdx24QuarterDefect_continuous.continuousOn
      exact ⟨cdx24QuarterDefect z, hpos z hz, fun w hw hZw => hmin (show w ∈ A from ⟨hw, hZw⟩)⟩
    · exact ⟨1, zero_lt_one, fun z hz hZz => False.elim (hne ⟨z, hz, hZz⟩)⟩
  choose d hd hmargin using hOne
  exact ⟨d, hd, hmargin⟩

/-- Every shell contact of a closed Whitney-clear set is captured by a single
admissible positive-margin trim, chosen for that closed set. -/
theorem cdx24_closed_whitney_clear_shell_inter_sub_trim
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {Z : Set M} (hZ : IsClosed Z)
    (hW : ∀ l, Disjoint (Set.range (Qv.Q.S.whitney l).core) Z) :
    ∃ d : Qv.Q.S.κ → ℝ, (∀ l, 0 < d l) ∧
      Z ∩ s24cParTorusShellUnion Qv ⊆ cdx24ParFarQuarterUnion Qv d := by
  obtain ⟨d, hd, hm⟩ := cdx24_closed_whitney_clear_has_shell_margin Qv hLift hZ hW
  refine ⟨d, hd, ?_⟩
  rintro x ⟨hxZ, hxShell⟩
  rcases Set.mem_iUnion.mp hxShell with ⟨l, z, hz, rfl⟩
  exact Set.mem_iUnion.mpr ⟨l, z, ⟨hz, hm l z hz hxZ⟩, rfl⟩

/-- Under the native foreign-base probe, only the same-index corner shell can
obstruct a retained base or any closed puncture ball. No assumption on the kind
of that puncture is needed. -/
theorem cdx24_foreign_shell_clear_of_probe
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hp : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe)
    (l m : Qv.Q.S.κ) (hm : m ≠ l) :
    Disjoint (S1.B.swarmRetainedBase S1.ρ l)
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' s24cModelParTorusShell) ∧
    ∀ j : Fin (S1.C l).g, Disjoint (s24cPunctureClosedBall S1 l j)
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' s24cModelParTorusShell) := by
  have hsub : (Qv.Q.cornerChart m).chart.scaledEmbed '' s24cModelParTorusShell ⊆
      sub24_foreignBodyNeckObs Qv l := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨m, hm⟩, Or.inl (s24cParTorusShell_sub_carrier Qv hLift m hx)⟩
  exact ⟨(probe.hForce_retBase S1 hp l).mono_right hsub,
    fun j => (probe.hForce_localFill S1 hp l j).mono_right hsub⟩

end
#print axioms cdx24QuarterDefect_nonneg
#print axioms cdx24QuarterDefect_eq_zero_iff
#print axioms cdx24_closed_whitney_clear_has_shell_margin
#print axioms cdx24_closed_whitney_clear_shell_inter_sub_trim
#print axioms cdx24_foreign_shell_clear_of_probe
end Poincare4DModern.Core
