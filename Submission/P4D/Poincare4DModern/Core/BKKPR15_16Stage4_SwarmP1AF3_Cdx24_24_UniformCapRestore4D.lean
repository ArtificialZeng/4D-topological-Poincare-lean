import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_23_UniformShellMargin4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The frozen core clearance of the entire NoPar B-cap family controls a closed
locally finite union, even in the noncompact setting. -/
theorem cdx24_noPar_MB_coreUnion_closed
    {MB : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))}
    (hMB : V0ValidCapBV2_NoPar Qv hLift η_cap MB) :
    IsClosed (⋃ k : Qv.Q.S.κ, Set.range (MB k).disc.core) ∧
    (∀ l : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney l).core)
      (⋃ k : Qv.Q.S.κ, Set.range (MB k).disc.core)) := by
  let a₀ : attachingRegion :=
    ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  have hFrLF : LocallyFinite fun k : Qv.Q.S.κ => Set.range (MB k).disc.framing :=
    extra05E_lf_of_control_and_meet P.continuous_r P.proper_r Qv.Q.transverse_lf
      (fun m => ⟨(preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map a₀,
      ⟨a₀.1, (MB m).disc.agrees_boundary a₀⟩,
      ((Qv.Q.transverseSurface m).body.basisB_subset _ ⟨a₀, rfl⟩ |>
        fun h => Or.inl (Or.inl h))⟩) hMB.hSmall
  have hCoreLF := hFrLF.subset fun m => (MB m).disc.range_core_subset
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  refine ⟨hCoreLF.isClosed_iUnion (fun m => (isCompact_range (MB m).disc.core.continuous).isClosed), ?_⟩
  intro l
  exact disjoint_iUnion_right.mpr fun k => (hMB.hWhitneyCore k l).symm

/-- A positive per-corner margin simultaneously works for every B-cap core of
an arbitrary NoPar bundle. This is a post-selection margin, not a predeclared
margin independent of the cap family. -/
theorem cdx24_noPar_MB_shell_margin
    {MB : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))}
    (hMB : V0ValidCapBV2_NoPar Qv hLift η_cap MB) :
    ∃ d : Qv.Q.S.κ → ℝ, (∀ l, 0 < d l) ∧
      ∀ (k l : Qv.Q.S.κ) (u : ClosedD2) (z : Euc4),
        z ∈ s24cModelParTorusShell →
        (MB k).disc.core u = (Qv.Q.cornerChart l).chart.scaledEmbed z →
        d l ≤ cdx24QuarterDefect z := by
  obtain ⟨hc, hw⟩ := cdx24_noPar_MB_coreUnion_closed hMB
  obtain ⟨d, hd, hm⟩ := cdx24_closed_whitney_clear_has_shell_margin Qv hLift hc hw
  exact ⟨d, hd, fun k l u z hz he => hm l z hz
    (Set.mem_iUnion.mpr ⟨k, u, he⟩)⟩

/-- Exact equivalence for the missing original validity clause: after choosing the
uniform margin from the B-cap family, only its intersections with the actual
parallel tori outside that margin need be tested. The omitted near-quarter points
are provably clear. The forward implication does not ask for the larger shell to be clear. -/
theorem cdx24_noPar_MB_exact_iff_trimmed
    {MB : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))}
    (hMB : V0ValidCapBV2_NoPar Qv hLift η_cap MB) :
    ∃ d : Qv.Q.S.κ → ℝ, (∀ l, 0 < d l) ∧
      (V0ValidCapBV2 Qv hLift η_cap MB ↔
        ∀ k l (sgn : Bool) {α ρ : ℝ}
          (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
          Disjoint (Set.range (MB k).disc.core)
            ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
              (extra05_abs_le_16_of_le hα0 hα) hρ0
              (extra05_rho_le_32_of_le hα hρ)).torusMap ''
              swarmFullThickTorus4D ∩ cdx24ParFarQuarterUnion Qv d)) := by
  obtain ⟨d, hd, hm⟩ := cdx24_noPar_MB_shell_margin hMB
  refine ⟨d, hd, ?_, ?_⟩
  · intro h k l sgn α ρ hα0 hα hρ0 hρ
    exact (h.hCoreDisjPar k l sgn hα0 hα hρ0 hρ).mono_right Set.inter_subset_left
  · intro h
    refine hMB.toValidCapBV2 ?_
    intro k l sgn α ρ hα0 hα hρ0 hρ
    rw [Set.disjoint_left]
    rintro y ⟨u, rfl⟩ hy
    apply Set.disjoint_left.mp (h k l sgn hα0 hα hρ0 hρ) ⟨u, rfl⟩
    refine ⟨hy, ?_⟩
    rcases hy with ⟨w, hw, hEq⟩
    rw [((SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap_eq w)] at hEq
    have hz := s24c_parTorus_subset_modelParTorusShell sgn hα0 hα hρ0 hρ ⟨w, hw, rfl⟩
    exact Set.mem_iUnion.mpr ⟨l, swarmParTorusMap sgn α ρ w, ⟨hz, hm k l u _ hz hEq.symm⟩, hEq⟩

end

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- A uniform margin chosen after the NoPar output suffices for an exact packaging
if every moved B-core point avoids the corresponding admissible trim.
Unmoved points still inherit the original exact all-parameter protection. -/
theorem cdx24_restore_sep_uniform_trim
    (sep : Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1) :
    ∃ d : Qv.Q.S.κ → ℝ, (∀ l, 0 < d l) ∧
      ((∀ k (u : ClosedD2),
        (sep.M_B1 k).disc.core u = (oc.toF3S2.clean.capB k).disc.core u ∨
        (sep.M_B1 k).disc.core u ∉ cdx24ParFarQuarterUnion Qv d) →
        Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)) := by
  obtain ⟨d, hd, hm⟩ := cdx24_noPar_MB_shell_margin sep.validMB1
  refine ⟨d, hd, fun hMoved => cdx24_restore_sep_of_moved_MB_off_shell sep ?_⟩
  intro k u
  rcases hMoved k u with heq | hs
  · exact Or.inl heq
  · refine Or.inr fun hy => hs ?_
    rcases Set.mem_iUnion.mp hy with ⟨l, z, hz, heq⟩
    exact Set.mem_iUnion.mpr ⟨l, z, ⟨hz, hm k l u z hz heq.symm⟩, heq⟩

end
#print axioms cdx24_noPar_MB_coreUnion_closed
#print axioms cdx24_noPar_MB_shell_margin
#print axioms cdx24_noPar_MB_exact_iff_trimmed
#print axioms cdx24_restore_sep_uniform_trim
end Poincare4DModern.Core
