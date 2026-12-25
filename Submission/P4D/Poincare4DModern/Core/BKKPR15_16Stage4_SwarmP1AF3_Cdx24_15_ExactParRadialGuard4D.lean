import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_14_NormalFaceReduction4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

/-- A much narrower sufficient output guard than the broad closed Stage-C shell.
The positive radial imbalance of every allowed parallel torus is at most 1/5120. -/
def cdx24NarrowParShell : Set Euc4 :=
  {z ∈ s24cModelParTorusShell |
    0 < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ∧
    ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ (1 / 5120 : ℝ)}

theorem cdx24_parTorus_subset_narrowShell (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D ⊆ cdx24NarrowParShell := by
  rintro _ ⟨z, hz, rfl⟩
  have h := swarmParTorusMap_norm_bounds sgn hα0 hα hρ0 hρ hz
  refine ⟨s24c_parTorus_subset_modelParTorusShell sgn hα0 hα hρ0 hρ ⟨z, hz, rfl⟩,
    sub_pos.mpr h.2.2.2.1, ?_⟩
  have hs := Real.sin_le (show 0 ≤ α + 2 * ρ by linarith)
  have hb := h.2.1
  linarith

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Every allowed *full* parallel torus meets the corresponding original Whitney core.
In particular, replacing the large shell by the exact family of all permitted full tori
does not make that family admissible as a Whitney-clear extra Stage-1 obstacle. -/
theorem cdx24_fullParTorus_meets_own_whitney
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv) (l : Qv.Q.S.κ)
    (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    (((SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
      swarmFullThickTorus4D) ∩ Set.range (Qv.Q.S.whitney l).core).Nonempty := by
  -- `z` is a plain variable, so that comparisons never unfold the torus map.
  obtain ⟨z, hzd⟩ : ∃ z, z = torusThickMap torusBaseE0 torusBaseE0 0 := ⟨_, rfl⟩
  let T := SwarmV5.swarmLiftParTorus Qv hLift l sgn
    (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)
  have hz : z ∈ swarmFullThickTorus4D := by
    rw [hzd]
    exact ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩
  have hsh := s24c_parTorus_subset_modelParTorusShell sgn hα0 hα hρ0 hρ
    (show swarmParTorusMap sgn α ρ z ∈ swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D from
      ⟨z, hz, rfl⟩)
  have hq : swarmParTorusMap sgn α ρ z ∈ DiffTop.ModelWhitneyQuarter := by
    rw [hzd]
    exact (swarmParTorusMap_mem_whitneyQuarter_iff sgn (extra05_abs_le_16_of_le hα0 hα)
      hρ0 (extra05_rho_le_32_of_le hα hρ) norm_torusBaseE0 norm_torusBaseE0
      (show ‖(0 : Euc 2)‖ ≤ 1 by simp)).2 ⟨rfl, rfl⟩
  refine ⟨T.torusMap z, ⟨z, hz, rfl⟩, ?_⟩
  rw [T.torusMap_eq]
  exact v5geom_whitney_covers_modelQuarter_in_thickening Qv hLift l hsh.1 hq

/-- The full-shell obstruction is present even for the narrower exact torus family,
not merely for the conservative closed envelope. No closedness assumption on Z is needed. -/
theorem cdx24_whitney_clear_Z_cannot_cover_fullParTorus
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv) (l : Qv.Q.S.κ)
    (Z : Set M) (hZ : Disjoint (Set.range (Qv.Q.S.whitney l).core) Z)
    (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    ¬ ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
      swarmFullThickTorus4D ⊆ Z) := by
  intro hsub
  obtain ⟨y, hyT, hyW⟩ := cdx24_fullParTorus_meets_own_whitney Qv hLift l sgn hα0 hα hρ0 hρ
  exact Set.disjoint_left.mp hZ hyW (hsub hyT)

/-- Literal separated-cap output from the NoPar bundle with only the thin, strictly-positive
radial region protected at moved B-cap points. All other B-cap points are already protected. -/
theorem cdx24_restore_sep_of_moved_MB_off_narrowShell
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1)
    (hMoved : ∀ k (u : ClosedD2),
      (sep.M_B1 k).disc.core u = (oc.toF3S2.clean.capB k).disc.core u ∨
        ∀ l, (sep.M_B1 k).disc.core u ∉
          (Qv.Q.cornerChart l).chart.scaledEmbed '' cdx24NarrowParShell) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  refine ⟨sep.toSeparatedCapsV2 ?_⟩
  intro k l sgn α ρ hα0 hα hρ0 hρ
  rw [Set.disjoint_left]
  rintro y ⟨u, rfl⟩ hy
  rcases hMoved k u with heq | hsafe
  · exact Set.disjoint_left.mp (oc.toF3S2.validB.hCoreDisjPar k l sgn hα0 hα hρ0 hρ)
      ⟨u, heq.symm⟩ hy
  · apply hsafe l
    rcases hy with ⟨z, hz, hEq⟩
    rw [((SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap_eq z)] at hEq
    exact ⟨swarmParTorusMap sgn α ρ z,
      cdx24_parTorus_subset_narrowShell sgn hα0 hα hρ0 hρ ⟨z, hz, rfl⟩, hEq⟩

end
#print axioms cdx24_parTorus_subset_narrowShell
#print axioms cdx24_fullParTorus_meets_own_whitney
#print axioms cdx24_whitney_clear_Z_cannot_cover_fullParTorus
#print axioms cdx24_restore_sep_of_moved_MB_off_narrowShell
end Poincare4DModern.Core
