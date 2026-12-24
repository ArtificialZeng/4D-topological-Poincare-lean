import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_36_ExactParamStepF4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- A post-Stage-1 quarter-coverage criterion. If the zero-defect shell points
lie in the interior of an already protected set, a positive-margin admissible
trim covers the rest of the shell. This does not require the entire original
Whitney-core union to lie in that protected interior. -/
theorem cdx24_shell_covered_by_interior_and_trim
    (A : Set M)
    (hQ : ∀ l z, z ∈ s24cModelParTorusShell → z ∈ DiffTop.ModelWhitneyQuarter →
      (Qv.Q.cornerChart l).chart.scaledEmbed z ∈ interior A) :
    ∃ d : Qv.Q.S.κ → ℝ, (∀ l, 0 < d l) ∧
      s24cParTorusShellUnion Qv ⊆ A ∪ cdx24ParFarQuarterUnion Qv d := by
  have hOne (l : Qv.Q.S.κ) :
      ∃ d : ℝ, 0 < d ∧ ∀ z ∈ s24cModelParTorusShell,
        (Qv.Q.cornerChart l).chart.scaledEmbed z ∉ A → d ≤ cdx24QuarterDefect z := by
    let C := (Qv.Q.cornerChart l).chart
    let B := s24cModelParTorusShell ∩ C.scaledEmbed ⁻¹' (interior A)ᶜ
    have hC : ContinuousOn C.scaledEmbed s24cModelParTorusShell :=
      (C.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono
        (fun z hz => Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (s24cModelParTorusShell_subset_ball2 hz)))
    have hBc : IsCompact B :=
      isCompact_s24cModelParTorusShell.of_isClosed_subset
        (hC.preimage_isClosed_of_isClosed isCompact_s24cModelParTorusShell.isClosed
          isOpen_interior.isClosed_compl) Set.inter_subset_left
    have hpos : ∀ z ∈ B, 0 < cdx24QuarterDefect z := by
      intro z hz
      refine lt_of_le_of_ne (cdx24QuarterDefect_nonneg z) ?_
      intro he
      exact hz.2 (hQ l z hz.1 ((cdx24QuarterDefect_eq_zero_iff z).mp he.symm))
    by_cases hne : B.Nonempty
    · obtain ⟨z, hz, hm⟩ := hBc.exists_isMinOn hne cdx24QuarterDefect_continuous.continuousOn
      exact ⟨_, hpos z hz, fun w hw h => hm (show w ∈ B from ⟨hw, fun hi => h (interior_subset hi)⟩)⟩
    · exact ⟨1, zero_lt_one, fun z hz h => False.elim
        (hne ⟨z, hz, fun hi => h (interior_subset hi)⟩)⟩
  choose d hd hm using hOne
  refine ⟨d, hd, ?_⟩
  rintro y hy
  rcases Set.mem_iUnion.mp hy with ⟨l, z, hz, rfl⟩
  by_cases h : (Qv.Q.cornerChart l).chart.scaledEmbed z ∈ A
  · exact Or.inl h
  · exact Or.inr (Set.mem_iUnion.mpr ⟨l, z, ⟨hz, hm l z hz h⟩, rfl⟩)

/-- This is the precise protection required by the parametric E/F driver.
It is weaker than requiring K_par itself to contain every full parallel torus. -/
def Cdx24FullTorProtected
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (K_par : Set M) : Prop :=
  ∀ l (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
    ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
      swarmFullThickTorus4D) ⊆ s24cStage1Obs Qv hLift S1 K_par

theorem cdx24_fullTorProtected_of_shell_cover
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) {K_par : Set M}
    (hCover : s24cParTorusShellUnion Qv ⊆ s24cStage1Obs Qv hLift S1 ∅ ∪ K_par) :
    Cdx24FullTorProtected S1 K_par := by
  intro l sgn α ρ hα0 hα hρ0 hρ y hy
  rcases hy with ⟨z, hz, rfl⟩
  have hy : (SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap z ∈
      s24cParTorusShellUnion Qv := by
    rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap_eq]
    exact Set.mem_iUnion.mpr ⟨l, _, s24c_parTorus_subset_modelParTorusShell sgn hα0 hα hρ0 hρ ⟨z,hz,rfl⟩, rfl⟩
  rcases hCover hy with ((hb | ht) | hl) | hp
  · exact Or.inl (Or.inl (hb.imp_right False.elim))
  · exact Or.inl (Or.inr ht)
  · exact Or.inr hl
  · exact Or.inl (Or.inl (Or.inr hp))

theorem cdx24_exists_trim_protecting_fullTor
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hQ : ∀ l z, z ∈ s24cModelParTorusShell → z ∈ DiffTop.ModelWhitneyQuarter →
      (Qv.Q.cornerChart l).chart.scaledEmbed z ∈ interior (s24cStage1Obs Qv hLift S1 ∅)) :
    ∃ K_par : Set M, IsClosed K_par ∧ K_par ⊆ s24cParTorusShellUnion Qv ∧
      (∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) K_par) ∧
      (∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) K_par) ∧
      Cdx24FullTorProtected S1 K_par := by
  obtain ⟨d, hd, hcov⟩ := cdx24_shell_covered_by_interior_and_trim
    (s24cStage1Obs Qv hLift S1 ∅) hQ
  obtain ⟨hc, hw, hcol⟩ := cdx24_parFarQuarter_admissible Qv hLift hFull d hd
  exact ⟨cdx24ParFarQuarterUnion Qv d, hc, cdx24_parFarQuarter_sub_shell Qv d,
    hw, hcol, cdx24_fullTorProtected_of_shell_cover S1 hcov⟩

end

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {Z_slab : Set M} {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab}

/-- A guarded Step C now yields the EXACT separated-cap output via the existing
parametric D/E engines and the exact Step F, not a NoPar bundle needing repair. -/
theorem cdx24_exact_sep_of_protected_stepC
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    (hZsl_cl : IsClosed Z_slab) (hZsl_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M} (hKcl : IsClosed K_par) (hKsub : K_par ⊆ s24cParTorusShellUnion Qv)
    (hCover : Cdx24FullTorProtected S1 K_par)
    (SC : S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B K_par) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) := by
  obtain ⟨SD⟩ := s24c_stepD_finWhitney_sweep Qv hLift hFull outCaps S1 C0 B hKcl SC
  obtain ⟨D_sub⟩ := sub24_pullIn_outerAnnulus_hits Qv hLift hFull outCaps S1 hClear C0 B hKcl hKsub SD
  let D := sub24_innerHits_to_s24c D_sub
  obtain ⟨E2⟩ := sub24_stepE2_paired_pushOff_baseCaps_param Qv hLift hFull outCaps S1 Z_slab
    hZsl_cl hZsl_disj C0 B hKcl D
  exact cdx24_stepF_exact_of_fullTor_cover Qv hLift hFull outCaps S1 hClear C0 B hKcl D E2 hCover

end
#print axioms cdx24_shell_covered_by_interior_and_trim
#print axioms cdx24_fullTorProtected_of_shell_cover
#print axioms cdx24_exists_trim_protecting_fullTor
#print axioms cdx24_exact_sep_of_protected_stepC
end Poincare4DModern.Core
