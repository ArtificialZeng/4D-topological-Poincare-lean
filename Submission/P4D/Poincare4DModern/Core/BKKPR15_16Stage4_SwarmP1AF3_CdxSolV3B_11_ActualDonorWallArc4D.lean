import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_10_DonorWallTargetPaths4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T_SelectedPoleTransfers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Actual selected crossing to a donor's external B-wall core

The pole-to-wall path is assembled from the zero-normal core torus and
a radial normal segment at the B attaching angle. It is clear of the
original source attaching region throughout, even at self-hits. This
allows point-level source-local transport to a fresh real wall target.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Classical Manifold ContDiff
open private s1_torusChordMap_zero from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage1Prep4D_V5
open private cdxUltra25B_parallelBdy_sub_stage from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_70_ActualDistinctHitPushDown4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- Connect the actual retained pole to an arbitrary zero-normal point of
the actual donor B attaching region. Neither leg enters the original
source attaching region. -/
theorem cdxSolV3B_assigned_pole_to_wallB_core
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel)
    (u : BoundaryS1) {N : Set M}
    (hN : (D.torus p).torusMap '' swarmFullThickTorus4D ⊆ N) :
    let q : attachingRegion := ⟨(boundaryS1ToD2 u,⟨0,mem_closedBall_self zero_le_one⟩),u.2⟩
    JoinedIn (N \ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ range (s2bParBdry p.1).map))
      ((D.torus p).torusMap (torusChordMap 0))
      ((D.torus p).torusMap (torusBasisBMap q)) := by
  intro q
  let T := D.torus p
  let V := N \ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ range (s2bParBdry p.1).map)
  have hFull (θ φ w : Euc 2) (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hw : ‖w‖ ≤ 1) :
      torusThickMap θ φ w ∈ swarmFullThickTorus4D := ⟨θ,φ,w,hθ,hφ,hw,rfl⟩
  have hPC : IsPathConnected (sphere (0:Euc 2) 1) := by
    apply isPathConnected_sphere _ _ zero_le_one
    rw [← Module.finrank_eq_rank (R := ℝ) (M := Euc2),finrank_euclideanSpace_fin]
    norm_num
  let S := sphere (0 : Euc 2) 1 ×ˢ sphere (0 : Euc 2) 1
  let f (z : Euc 2 × Euc 2) : Euc4 := torusThickMap z.1 z.2 0
  have hf : Continuous f := by
    have he : f = euc2ProdToEuc4 := by
      funext z
      simp [f,torusThickMap]
    rw [he]
    exact euc2ProdToEuc4CLM.continuous
  have hfFull : f '' S ⊆ swarmFullThickTorus4D := by
    rintro _ ⟨z,hz,rfl⟩
    exact hFull _ _ _ (mem_sphere_zero_iff_norm.mp hz.1)
      (mem_sphere_zero_iff_norm.mp hz.2) (by simp)
  have hfClear : T.torusMap '' (f '' S) ⊆ V := by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    have hzF := hfFull ⟨z,hz,rfl⟩
    refine ⟨hN ⟨_,hzF,rfl⟩,?_⟩
    rintro (hK|hb)
    · exact disjoint_left.mp T.disjoint_obstacle ⟨_,hzF,rfl⟩ hK
    · exact cdxSolV3B_liftedDonor_core_clear_allCapBdy hLift hCorner
        (cdxAstra25_partnerBase Sel p) false (D.num.offset_pos p) (D.num.offset_le p)
        (D.num.width_pos p) (D.num.width_le p) T ⟨z.1,hz.1⟩ ⟨z.2,hz.2⟩
        (cdxSolV3B_parallelBdry_sub_allCapBdy (sep := sep) p.1 hb)
  have hθ0 : torusBaseE0 ∈ sphere (0:Euc 2) 1 := mem_sphere_zero_iff_norm.mpr norm_torusBaseE0
  have hθ1 : torusAntiE0 ∈ sphere (0:Euc 2) 1 := mem_sphere_zero_iff_norm.mpr norm_torusAntiE0
  have hPath := ((hPC.prod hPC).joinedIn (torusBaseE0,torusBaseE0) ⟨hθ0,hθ0⟩
    (torusAntiE0,u.1) ⟨hθ1,u.2⟩).map hf.continuousOn
  have hFirst := (hPath.map (T.htor_cd.continuousOn.mono (hfFull.trans T.htor_dom_full))).mono hfClear
  change JoinedIn V (T.torusMap (torusThickMap torusBaseE0 torusBaseE0 0))
    (T.torusMap (torusThickMap torusAntiE0 u.1 0)) at hFirst
  let g (w : Euc 2) : Euc4 := torusThickMap torusAntiE0 u.1 w
  have hg : Continuous g := (contDiff_torusThickMap_v torusAntiE0 u.1).continuous
  have hdist : (1/16:ℝ) ≤ ‖torusAntiE0-torusBaseE0‖^2 + ‖u.1-torusBaseE0‖^2 := by
    have hh : ‖torusAntiE0-torusBaseE0‖^2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      norm_num [torusAntiE0,torusBaseE0]
    rw [hh]
    nlinarith [sq_nonneg ‖u.1-torusBaseE0‖]
  have hgSub : g '' ClosedD2 ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨((⟨torusAntiE0,hθ1⟩,u),⟨w,hw⟩),⟨hdist,mem_univ _⟩,rfl⟩
  have hgClear : T.torusMap '' (g '' ClosedD2) ⊆ V := by
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    have hgw := hgSub ⟨w,hw,rfl⟩
    have hf' := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hgw
    refine ⟨hN ⟨_,hf',rfl⟩,?_⟩
    rintro (hK|hb)
    · exact disjoint_left.mp T.disjoint_obstacle ⟨_,hf',rfl⟩ hK
    · exact disjoint_left.mp (D.properties.2.2.1 p p.1.1) ⟨_,hgw,rfl⟩
        (cdxUltra25B_parallelBdy_sub_stage (sep := sep) p.1 hb)
  have hz0 : (0:Euc 2) ∈ ClosedD2 := mem_closedBall_self zero_le_one
  have hz1 : torusAntiE0 ∈ ClosedD2 := mem_closedBall_zero_iff.mpr norm_torusAntiE0.le
  have hSecond := ((((convex_closedBall (0:Euc 2) 1).isPathConnected ⟨0,hz0⟩).joinedIn
    0 hz0 torusAntiE0 hz1).map hg.continuousOn).map
      (T.htor_cd.continuousOn.mono (hgSub.trans T.htor_dom))
  have hSecond' := hSecond.mono hgClear
  change JoinedIn V (T.torusMap (torusThickMap torusAntiE0 u.1 0))
    (T.torusMap (torusThickMap torusAntiE0 u.1 torusAntiE0)) at hSecond'
  have hEnd : torusBasisBMap q = torusThickMap torusAntiE0 u.1 torusAntiE0 := by
    simp [torusBasisBMap,q,boundaryS1ToD2,rotAngle2D_zero]
  change JoinedIn V (T.torusMap (torusChordMap 0)) (T.torusMap (torusBasisBMap q))
  have hEq0 := congrArg T.torusMap s1_torusChordMap_zero
  have hEq1 := congrArg T.torusMap hEnd
  exact (congrArg₂ (JoinedIn V) hEq0 hEq1).mpr (hFirst.trans hSecond')

/-- Actual selected crossing to the assigned external B-wall core,
within any open room containing the partner core, its Stage-1 body, and
the assigned full donor. The path avoids the source boundary even for
a self-hit. -/
theorem cdxSolV3B_selected_to_donorWallB_core
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) (u : BoundaryS1)
    {N : Set M} (hN : IsOpen N)
    (hCore : range (G.C (Sel.partner p.1 p.2).1).disc.core ⊆ N)
    (hStage : (S1.T (Sel.partner p.1 p.2).1.1).stage.toThickened.thickening ⊆ N)
    (hDonor : (D.torus p).torusMap '' swarmFullThickTorus4D ⊆ N) :
    let q : attachingRegion := ⟨(boundaryS1ToD2 u,⟨0,mem_closedBall_self zero_le_one⟩),u.2⟩
    JoinedIn (N \ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ range (s2bParBdry p.1).map))
      ((G.C p.1).disc.core p.2.1)
      ((D.torus p).torusMap (torusBasisBMap q)) :=
  (cdxAstraV3B_path_to_assigned_pole_in D p hN hCore hStage).trans
    (cdxSolV3B_assigned_pole_to_wallB_core hCorner D p u hDonor)

#print axioms cdxSolV3B_assigned_pole_to_wallB_core
#print axioms cdxSolV3B_selected_to_donorWallB_core

end Poincare4DModern.Core
