import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06A1_ParTorusTwoWallPrims4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_02C2_Stage1Clear4D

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

/-- Parallel model torus avoidance of every lifted arched crescent. -/
theorem cdx24_liftParTorus_disj_crescentUnion
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ8 : ρ ≤ α / 8) :
    Disjoint ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap ''
      swarmFullThickTorus4D) (extra05E_crescentUnion Qv) := by
  rw [Set.disjoint_left]
  rintro y ⟨w, hw, rfl⟩ hy
  rcases Set.mem_iUnion.mp hy with ⟨m, z, hzC, hzEq⟩
  rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap_eq w] at hzEq
  let w0 : Euc4 := swarmParTorusMap sgn α ρ w
  have hwS : w0 ∈ s24cModelParTorusShell :=
    s24c_parTorus_subset_modelParTorusShell sgn hα0 hα200 hρ0 hρ8 ⟨w, hw, rfl⟩
  have hw4 : w0 ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2 hwS))
  have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (v0ModelArchedCrescent_bounds hzC).2.2.2.2.2.1)
  change (Qv.Q.cornerChart m).chart.scaledEmbed z =
    (Qv.Q.cornerChart l).chart.scaledEmbed w0 at hzEq
  by_cases hlm : l = m
  · subst m
    have hEq : w0 = z := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn
      (Qv.Q.cornerChart l).scale_four.le hw4 hz4 hzEq.symm
    have hlt := (swarmParTorusMap_norm_bounds sgn hα0 hα200 hρ0 hρ8 hw).2.2.2.1
    have hle := (v0ModelArchedCrescent_bounds hzC).2.1
    change swarmParTorusMap sgn α ρ w = z at hEq
    rw [hEq] at hlt
    linarith only [hlt, hle]
  · have hwImg : (Qv.Q.cornerChart l).chart.scaledEmbed w0 ∈
        (Qv.Q.cornerChart l).chart.imgBall :=
      (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
        ⟨w0, hw4, rfl⟩
    have hzImg : (Qv.Q.cornerChart m).chart.scaledEmbed z ∈
        (Qv.Q.cornerChart m).chart.imgBall :=
      (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
        ⟨z, hz4, rfl⟩
    exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hlm)
      hwImg (hzEq ▸ hzImg)

/-- Global crescent clearance includes the glued neck as well as the model part. -/
theorem cdx24_stage1_torus_disj_crescentUnion
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (extra05E_crescentUnion Qv) := by
  have hEx := hClear.2.2.2.1 k j
  have hKd := hClear.2.2.1 k j
  cases hk : S1.kind k j with
  | localFill =>
    rw [hk] at hEx
    exact hEx.2.mono_right (hCr_sub.trans (Set.subset_union_left.trans Set.subset_union_left))
  | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
    rw [hk] at hEx hKd
    obtain ⟨K_n, _, hsub, hKn_disj⟩ := hEx
    obtain ⟨hα0, hα200, hρ8, _, _⟩ := hKd
    exact (Disjoint.union_left
      (hKn_disj.mono_right (hCr_sub.trans (Set.subset_union_left.trans Set.subset_union_left)))
      (cdx24_liftParTorus_disj_crescentUnion Qv hLift hFull l sgn hα hρ0 hρ hα0 hα200 hρ8)).mono_left hsub

/-- Separates the two cap-boundary walls from the closed static obstacle at empty K_par. -/
theorem cdx24_baseObs_empty_split
    (Qv : P1APreparedStage3Output_v5 η P) :
    s24cBaseObs Qv ∅ =
      (v0Stage4Obs_noCapBdy Qv ∪ extra05E_crescentUnion Qv) ∪ v0AllCapBdy Qv := by
  ext y
  simp only [s24cBaseObs, v0Stage4Obs, v0Stage4Obs_noCapBdy, v0AllCapBdy,
    Set.union_empty, Set.mem_union]
  tauto

/-- Unlike the full obstacle, its non-wall part is both closed and disjoint from every Stage-1 torus. -/
theorem cdx24_stage1_torus_static_noWalls
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    IsClosed (v0Stage4Obs_noCapBdy Qv ∪ extra05E_crescentUnion Qv) ∧
    Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D)
      (v0Stage4Obs_noCapBdy Qv ∪ extra05E_crescentUnion Qv) :=
  ⟨(v0Stage4Obs_noCapBdy_isClosed Qv hLift).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull),
    (s31c_stage1_torus_avoid_obs_noCapBdy Qv hLift S1 hClear.2.1 k j).union_right
      (cdx24_stage1_torus_disj_crescentUnion Qv hLift hFull hCr_sub S1 hClear k j)⟩

end

#print axioms cdx24_liftParTorus_disj_crescentUnion
#print axioms cdx24_stage1_torus_disj_crescentUnion
#print axioms cdx24_baseObs_empty_split
#print axioms cdx24_stage1_torus_static_noWalls

end Poincare4DModern.Core
