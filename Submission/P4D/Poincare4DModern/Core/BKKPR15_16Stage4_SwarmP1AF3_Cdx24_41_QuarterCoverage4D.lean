import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_40_GuardedSweepExactAssembly4D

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
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The interior of the local puncture product really maps into the interior
of the closed local obstacle for every handoff admitted by the kept-base probe. -/
theorem cdx24_localProduct_mem_interior
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (kp : R2BKeptBaseProbe Qv hLift)
    (hProbe : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) kp.Z_kept)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (p : StandardHandle)
    (hu : ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j)
    (hv : ‖(p.2 : Euc 2)‖ < 1) :
    (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈
      interior (s24cPunctureClosedBall S1 l j) := by
  obtain ⟨U, hUo, hUsub, hUc, hUb, _⟩ := kp.hLoc_chart S1 hProbe l j
  let A : Set Euc4 := {z | ‖euc4FstCLM z - (S1.C l).u j‖ < (S1.δ l).1 j ∧ ‖euc4SndCLM z‖ < 1}
  have hAo : IsOpen A :=
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hAprod : A ⊆ euc2ProdToEuc4 ''
      (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ Metric.closedBall (0 : Euc 2) 1) := by
    intro z hz
    refine ⟨(euc4FstCLM z, euc4SndCLM z), ⟨?_, ?_⟩, ?_⟩
    · exact Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hz.1.le)
    · exact mem_closedBall_zero_iff.mpr hz.2.le
    · ext i; fin_cases i <;> rfl
  have hAopen := s24c_isOpen_image_of_bij_fderiv hUo hUc hUb hAo (hAprod.trans hUsub)
  have hAball : A ⊆ handleToEuc4 '' {q : StandardHandle |
      ‖(q.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j} := by
    intro z hz
    have h1 : ‖euc4FstCLM z‖ ≤ 1 := by
      have ht := norm_add_le (euc4FstCLM z - (S1.C l).u j) ((S1.C l).u j)
      rw [sub_add_cancel] at ht
      linarith [hz.1, (S1.C l).size_in (S1.δ l) j]
    let q : StandardHandle :=
      (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr h1⟩,
       ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2.le⟩)
    refine ⟨q, hz.1.le, ?_⟩
    ext i; fin_cases i <;> rfl
  have hpA : handleToEuc4 p ∈ A := by
    simpa [A, handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using And.intro hu hv
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hAopen.mem_nhds ⟨_, hpA, rfl⟩) (Set.image_mono hAball))

/-- No local-fill core point or core seam is missing from the interior of the
actual Step-C obstacle. Only strict interiors of parallel punctures can be
missing (apart from the outer boundary, excluded separately by collar clearance). -/
theorem cdx24_core_mem_interior_obs_of_offParPunctures
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (kp : R2BKeptBaseProbe Qv hLift)
    (hProbe : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) kp.Z_kept)
    (l : Qv.Q.S.κ) (x : ClosedD2) (hx : ‖(x : Euc 2)‖ < 1)
    (hOff : ∀ j, S1.isParTorus l j → (S1.δ l).1 j ≤ ‖(x : Euc 2) - (S1.C l).u j‖) :
    (Qv.Q.S.whitney l).core x ∈ interior (s24cStage1Obs Qv hLift S1 ∅) := by
  let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hp : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) = (Qv.Q.S.whitney l).core x :=
    S1.B.swarmF_core_eq S1.ρ l x
  have hR : S1.B.swarmRetainedBase S1.ρ l ⊆ s24cStage1Obs Qv hLift S1 ∅ := by
    intro y hy
    refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, ?_⟩))
    rw [S1.stage1_thickening_eq l]; exact Or.inl hy
  have hT (j : Fin (S1.C l).g) : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆
      s24cStage1Obs Qv hLift S1 ∅ := by
    intro y hy
    refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, ?_⟩))
    rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
  rw [← hp]
  by_cases hstr : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖(x : Euc 2) - (S1.C l).u j‖
  · exact interior_mono hR (cdx24_strictRetained_mem_interior S1 l p hx
      (mem_ball_self zero_lt_one) hstr)
  · push Not at hstr
    obtain ⟨j, hj⟩ := hstr
    rcases lt_or_eq_of_le hj with hlt | heq
    · have hn : ¬ S1.isParTorus l j := fun h => (not_lt_of_ge (hOff j h)) hlt
      have hL : s24cPunctureClosedBall S1 l j ⊆ s24cStage1Obs Qv hLift S1 ∅ := by
        intro y hy
        refine Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩)
        cases hk : S1.kind l j with
        | parallelTorus => exact False.elim (hn (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
        | localFill => exact hy
      exact interior_mono hL (cdx24_localProduct_mem_interior S1 kp hProbe l j p hlt (by simp [p]))
    · exact interior_mono (Set.union_subset hR (hT j))
        (cdx24_seam_mem_interior_retTor S1 l j p heq (mem_ball_self zero_lt_one))

/-- Frozen full-shell quarter coverage reduces to only strict parallel
puncture interiors. The outer radial boundary cannot occur in the shell. -/
theorem cdx24_quarter_coverage_of_offParPunctures
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (kp : R2BKeptBaseProbe Qv hLift)
    (hProbe : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) kp.Z_kept)
    (hOff : ∀ l (x : ClosedD2),
      (Qv.Q.S.whitney l).core x ∈ (Qv.Q.cornerChart l).chart.scaledEmbed '' s24cModelParTorusShell →
      ∀ j, S1.isParTorus l j → (S1.δ l).1 j ≤ ‖(x : Euc 2) - (S1.C l).u j‖) :
    ∀ l z, z ∈ s24cModelParTorusShell → z ∈ DiffTop.ModelWhitneyQuarter →
      (Qv.Q.cornerChart l).chart.scaledEmbed z ∈ interior (s24cStage1Obs Qv hLift S1 ∅) := by
  intro l z hz hq
  obtain ⟨x, hx⟩ := SwarmV5Geom.v5geom_whitney_covers_modelQuarter_in_thickening Qv hLift l hz.1 hq
  have hshell : (Qv.Q.S.whitney l).core x ∈
      (Qv.Q.cornerChart l).chart.scaledEmbed '' s24cModelParTorusShell := ⟨z, hz, hx.symm⟩
  have hxlt : ‖(x : Euc 2)‖ < 1 := by
    by_contra h
    have heq : ‖(x : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (le_of_not_gt h)
    let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hp : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) = (Qv.Q.S.whitney l).core x :=
      S1.B.swarmF_core_eq S1.ρ l x
    have hc := cdx24_retained_outer_mem_collar S1 l p heq
    rw [hp] at hc
    exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear l l)
      (s24cParTorusShell_sub_carrier Qv hLift l hshell) (Set.image_subset_range _ _ hc)
  rw [← hx]
  exact cdx24_core_mem_interior_obs_of_offParPunctures S1 kp hProbe l x hxlt (hOff l x hshell)

theorem cdx24_exists_trim_protecting_fullTor_of_offParPunctures
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (kp : R2BKeptBaseProbe Qv hLift)
    (hProbe : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) kp.Z_kept)
    (hOff : ∀ l (x : ClosedD2),
      (Qv.Q.S.whitney l).core x ∈ (Qv.Q.cornerChart l).chart.scaledEmbed '' s24cModelParTorusShell →
      ∀ j, S1.isParTorus l j → (S1.δ l).1 j ≤ ‖(x : Euc 2) - (S1.C l).u j‖) :
    ∃ K_par : Set M, IsClosed K_par ∧ K_par ⊆ s24cParTorusShellUnion Qv ∧
      (∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) K_par) ∧
      (∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) K_par) ∧
      Cdx24FullTorProtected S1 K_par :=
  cdx24_exists_trim_protecting_fullTor hFull S1
    (cdx24_quarter_coverage_of_offParPunctures S1 kp hProbe hOff)

end
#print axioms cdx24_localProduct_mem_interior
#print axioms cdx24_core_mem_interior_obs_of_offParPunctures
#print axioms cdx24_quarter_coverage_of_offParPunctures
#print axioms cdx24_exists_trim_protecting_fullTor_of_offParPunctures
end Poincare4DModern.Core
