import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02S_ActualDonorPolePaths4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06A1_ParTorusTwoWallPrims4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Actual donor pole to B-wall target paths

The zero-normal core torus of each actual parallel donor avoids both
prepared attaching walls, including its previously unpunctured hole.
One may therefore move from the retained pole through the full donor
core and exit to the external B attaching point in its punctured region
without encountering the original source attaching boundary.

This is a path for a later source-local transfer. It is not itself
an embedded wall-contact patch with full normal framing.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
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

/-- Every actual parallel A/B branch attachment is contained in the full
prepared attaching-wall union, including the entire normal disk. -/
theorem cdxSolV3B_parallelBdry_sub_allCapBdy
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    range (s2bParBdry x).map ⊆ v0AllCapBdy Qv := by
  have hBoth (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (hp : S1.isParTorus k (j.cast (sep.hG_eq k))) :
      range ((S1.T k).stage.toThickened.basisA j).map ⊆ v0AllCapBdy Qv ∧
      range ((S1.T k).stage.toThickened.basisB j).map ⊆ v0AllCapBdy Qv := by
    let j' := j.cast (sep.hG_eq k)
    obtain ⟨hG,_,hBA,hBB⟩ := S1.stage1_basis_props k
    have hj : j'.cast hG.symm = j := Fin.ext rfl
    have hA (q : attachingRegion) := hBA j' q
    have hB (q : attachingRegion) := hBB j' q
    simp only [hj] at hA hB
    cases hk : S1.kind k j' with
    | localFill =>
      exact False.elim (by
        have h : S1.isParTorus k j' := hp
        simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk] at h)
    | parallelTorus l sgn α ρ hα hρ0 hρ hTA hTB =>
      constructor
      · rintro _ ⟨q,rfl⟩
        rw [hA q,hTA q]
        apply mem_iUnion.mpr
        refine ⟨l,Or.inl ?_⟩
        rw [((Qv.capSmooth l (extra05_capAIdx Qv l)).swarmParSubCap sgn
          (show |8*α| ≤ 1/2 by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]; linarith)
          hρ0 hρ).disc.agrees_boundary q]
        exact ⟨_,rfl⟩
      · rintro _ ⟨q,rfl⟩
        rw [hB q,hTB q]
        apply mem_iUnion.mpr
        refine ⟨l,Or.inr ?_⟩
        rw [((Qv.capSmooth l (extra05_capBIdx Qv l)).swarmParSubCap sgn
          (extra05E_abs_neg_eight_le_half hα) hρ0 hρ).disc.agrees_boundary q]
        exact ⟨_,rfl⟩
  rcases x with ⟨k,⟨j|j,h⟩⟩
  · exact (hBoth k j h).1
  · exact (hBoth k j h).2

/-- Zero-normal points of an actual lifted parallel torus, even in the
filled chord hole, avoid every prepared A/B wall. This uses the exact
compiled two-wall identities at zero normal coordinate. -/
theorem cdxSolV3B_liftedDonor_core_clear_allCapBdy
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1/200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α/8)
    {hα : |α| ≤ 1/16} {hρ : ρ ≤ 1/32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ)
    (θ φ : BoundaryS1) :
    T.torusMap (torusThickMap θ.1 φ.1 0) ∉ v0AllCapBdy Qv := by
  intro hmem
  let v : Euc 2 := 0
  have hθ := mem_sphere_zero_iff_norm.mp θ.2
  have hφ := mem_sphere_zero_iff_norm.mp φ.2
  have hv0 : |v 0| < 5/4 := by simp [v]
  have hv1 : |v 1| < 5/4 := by simp [v]
  let z := swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v)
  have hz : z ∈ closedBall (0 : Euc4) 4 :=
    ball_subset_closedBall (ball_subset_ball (by norm_num)
      (v0_cliffRhoSq_swarmParTorusMap sgn hα hρ0 hρ hθ hφ hv0 hv1).2)
  rw [T.torusMap_eq] at hmem
  change (Qv.Q.cornerChart l).chart.scaledEmbed z ∈ _ at hmem
  rcases mem_iUnion.mp hmem with ⟨m,⟨p,hp⟩|⟨p,hp⟩⟩
  · have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map p =
        (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianA.framing p.1) := by
      rw [hLift.basisA_map_eq m p]
      exact congrArg _ (swarmModelMeridianA.agrees_boundary p).symm
    have hp4 := ball_subset_closedBall (ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmModelMeridianA_framing_subset_ball2 ⟨p.1,rfl⟩))
    by_cases hml : m = l
    · subst m
      have he := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
        hz hp4 (hp.symm.trans hp_eq)
      obtain ⟨_,_,_,hv⟩ := (s24c_swarmParTorusMap_mem_meridianA_iff
        sgn hα0 hα200 hρ0 hρ8 θ φ hv0 hv1).mp ⟨p,he⟩
      simp [v,r2bVWall_zero] at hv
    · have h1 := (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall
        (Qv.Q.cornerChart l).scale_four.le ⟨_,hz,rfl⟩
      have h2 := (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall
        (Qv.Q.cornerChart m).scale_four.le ⟨_,hp4,rfl⟩
      rw [← hp_eq,hp] at h2
      exact disjoint_left.mp (hCorner (Ne.symm hml)) h1 h2
  · have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map p =
        (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
      rw [hLift.basisB_map_eq m p]
      exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
    have hp4 := ball_subset_closedBall (ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmModelMeridianB_framing_subset_ball2 ⟨p.1,rfl⟩))
    by_cases hml : m = l
    · subst m
      have he := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
        hz hp4 (hp.symm.trans hp_eq)
      obtain ⟨_,_,_,hv⟩ := (r2b_swarmParTorusMap_mem_meridianB_iff
        sgn hα0 hα200 hρ0 hρ8 θ φ hv0 hv1).mp ⟨p,he⟩
      have hn : 0 < stripDeriv (v 1) := zero_lt_one.trans_le (stripDeriv_bounds _).1
      have hi := inv_pos.mpr hn
      change 0 = -(stripDeriv (v 1))⁻¹ at hv
      linarith
    · have h1 := (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall
        (Qv.Q.cornerChart l).scale_four.le ⟨_,hz,rfl⟩
      have h2 := (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall
        (Qv.Q.cornerChart m).scale_four.le ⟨_,hp4,rfl⟩
      rw [← hp_eq,hp] at h2
      exact disjoint_left.mp (hCorner (Ne.symm hml)) h1 h2

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxSolV3B_parallelBdry_sub_allCapBdy
#print axioms Poincare4DModern.Core.cdxSolV3B_liftedDonor_core_clear_allCapBdy
