import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_55_RadialBarrier4D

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
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

def cdx24ExactClosedParGuardUnion (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ l : Qv.Q.S.κ, (Qv.Q.cornerChart l).chart.scaledEmbed '' cdx24ModelExactClosedParGuard

def cdx24FullParUnion (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ l : Qv.Q.S.κ, (Qv.Q.cornerChart l).chart.scaledEmbed '' cdx24ModelFullParUnion

theorem cdx24_exactClosedParGuardUnion_sub_narrow :
    cdx24ExactClosedParGuardUnion Qv ⊆ s24cNarrowParShellClUnion Qv :=
  Set.iUnion_mono fun _ => Set.image_mono cdx24_modelExactClosedParGuard_sub_narrow

theorem cdx24_fullParUnion_sub_exactClosed :
    cdx24FullParUnion Qv ⊆ cdx24ExactClosedParGuardUnion Qv :=
  Set.iUnion_mono fun _ => Set.image_mono cdx24_modelFullParUnion_subset_exactClosed

theorem cdx24_exactClosedParGuardUnion_isClosed
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift) :
    IsClosed (cdx24ExactClosedParGuardUnion Qv) := by
  have hball : cdx24ModelExactClosedParGuard ⊆ Metric.closedBall (0 : Euc4) 4 :=
    fun z hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2 (cdx24_modelExactClosedParGuard_sub_narrow hz).1))
  refine (hFull.cornerChart_lf.subset fun l => ?_).isClosed_iUnion fun l => ?_
  · rintro _ ⟨z,hz,rfl⟩
    exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
      ⟨z,hball hz,rfl⟩
  · exact (cdx24_modelExactClosedParGuard_compact.image_of_continuousOn
      (((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono hball)).isClosed

theorem cdx24_exactClosedParGuardUnion_eq_closure
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift) :
    cdx24ExactClosedParGuardUnion Qv = closure (cdx24FullParUnion Qv) := by
  refine le_antisymm ?_ (closure_minimal cdx24_fullParUnion_sub_exactClosed
    (cdx24_exactClosedParGuardUnion_isClosed hFull))
  rintro y hy
  obtain ⟨l,z,hz,rfl⟩ := Set.mem_iUnion.mp hy
  let G := (Qv.Q.cornerChart l).chart.scaledEmbed
  let D := Metric.closedBall (0 : Euc4) 4
  have hG : ContinuousOn G D :=
    (Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le
  have hball : cdx24ModelExactClosedParGuard ⊆ D :=
    fun w hw => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2 (cdx24_modelExactClosedParGuard_sub_narrow hw).1))
  let T : Set Euc4 := D ∩ G ⁻¹' closure (cdx24FullParUnion Qv)
  have hTcl : IsClosed T := hG.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_closure
  have hsub : cdx24ModelFullParUnion ⊆ T := fun w hw =>
    ⟨hball (cdx24_modelFullParUnion_subset_exactClosed hw),
      subset_closure (Set.mem_iUnion.mpr ⟨l,w,hw,rfl⟩)⟩
  have hT : z ∈ T := closure_minimal hsub hTcl (cdx24_modelExactClosedParGuard_eq_closure ▸ hz)
  exact hT.2

/-- Literal frozen all-parameter protection is exactly coverage of the
explicit minimal compactified model family, whenever the containing obstacle
is closed. -/
theorem cdx24_fullTorProtected_iff_exactClosedGuard
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) {K_par : Set M}
    (hK : IsClosed K_par) :
    Cdx24FullTorProtected S1 K_par ↔
      cdx24ExactClosedParGuardUnion Qv ⊆ s24cStage1Obs Qv hLift S1 K_par := by
  constructor
  · intro h
    rw [cdx24_exactClosedParGuardUnion_eq_closure hFull]
    refine closure_minimal ?_ (s24cStage1Obs_isClosed Qv hLift hFull S1 hK)
    intro y hy
    obtain ⟨l,z,⟨sgn,α,ρ,hα0,hα,hρ0,hρ,w,hw,rfl⟩,rfl⟩ := Set.mem_iUnion.mp hy
    apply h l sgn hα0 hα hρ0 hρ
    refine ⟨w,hw,?_⟩
    exact (SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap_eq w
  · intro h l sgn α ρ hα0 hα hρ0 hρ y hy
    obtain ⟨w,hw,rfl⟩ := hy
    apply h
    apply cdx24_fullParUnion_sub_exactClosed
    rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap_eq]
    exact Set.mem_iUnion.mpr ⟨l,_,⟨sgn,α,ρ,hα0,hα,hρ0,hρ,w,hw,rfl⟩,rfl⟩

/-- Unlike subtracting the interior, this subtracts the entire existing
obstacle and closes only the truly uncovered part. It is the least closed
post-Stage-1 guard which can deliver literal full-torus coverage. -/
def cdx24LeastPostGuard (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  closure (cdx24ExactClosedParGuardUnion Qv \ s24cStage1Obs Qv hLift S1 ∅)

theorem cdx24_stage1Obs_eq_empty_union
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (K_par : Set M) :
    s24cStage1Obs Qv hLift S1 K_par = s24cStage1Obs Qv hLift S1 ∅ ∪ K_par := by
  ext y; simp [s24cStage1Obs,s24cBaseObs]; tauto

theorem cdx24_leastPostGuard_spec
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    IsClosed (cdx24LeastPostGuard S1) ∧
    cdx24LeastPostGuard S1 ⊆ cdx24ExactClosedParGuardUnion Qv ∧
    Cdx24FullTorProtected S1 (cdx24LeastPostGuard S1) ∧
    ∀ {K_par : Set M}, IsClosed K_par → Cdx24FullTorProtected S1 K_par →
      cdx24LeastPostGuard S1 ⊆ K_par := by
  refine ⟨isClosed_closure,closure_minimal Set.sdiff_subset
    (cdx24_exactClosedParGuardUnion_isClosed hFull),?_,?_⟩
  · apply (cdx24_fullTorProtected_iff_exactClosedGuard hFull S1 isClosed_closure).2
    rw [cdx24_stage1Obs_eq_empty_union]
    intro y hy
    by_cases h : y ∈ s24cStage1Obs Qv hLift S1 ∅
    · exact Or.inl h
    · exact Or.inr (subset_closure ⟨hy,h⟩)
  · intro K_par hK hCover
    apply closure_minimal _ hK
    intro y hy
    have hh := (cdx24_fullTorProtected_iff_exactClosedGuard hFull S1 hK).1 hCover hy.1
    rw [cdx24_stage1Obs_eq_empty_union] at hh
    exact hh.resolve_left hy.2

theorem cdx24_leastPostGuard_obstacle_eq
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    s24cStage1Obs Qv hLift S1 (cdx24LeastPostGuard S1) =
      s24cStage1Obs Qv hLift S1 ∅ ∪ cdx24ExactClosedParGuardUnion Qv := by
  have h := cdx24_leastPostGuard_spec hFull S1
  rw [cdx24_stage1Obs_eq_empty_union]
  refine le_antisymm (Set.union_subset_union_right _ h.2.1) ?_
  intro y hy
  rcases hy with h0 | hG
  · exact Or.inl h0
  · have hh := (cdx24_fullTorProtected_iff_exactClosedGuard hFull S1 h.1).1 h.2.2.1 hG
    rwa [cdx24_stage1Obs_eq_empty_union] at hh

end

#print axioms cdx24_exactClosedParGuardUnion_sub_narrow
#print axioms cdx24_fullParUnion_sub_exactClosed
#print axioms cdx24_exactClosedParGuardUnion_isClosed
#print axioms cdx24_exactClosedParGuardUnion_eq_closure
#print axioms cdx24_fullTorProtected_iff_exactClosedGuard
#print axioms cdx24_stage1Obs_eq_empty_union
#print axioms cdx24_leastPostGuard_spec
#print axioms cdx24_leastPostGuard_obstacle_eq
end Poincare4DModern.Core
