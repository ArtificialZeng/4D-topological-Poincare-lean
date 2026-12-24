import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_11_TwoWallOpenBase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The prescribed parallel attaching regions lie in the original cap
framings. Consequently the closed local-fill balls are disjoint from
these seams already by the literal Stage-1 kind clearance, without
adding the stronger closed-local-fill Stage-1 input. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}

theorem cdxUltra25_parallel_seam_subset_own_torus
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) :
    Set.range (extra05E_sub25_parBdry x).map ⊆
      (S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 '' modelPuncturedTorus4D := by
  rintro _ ⟨q, rfl⟩
  rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
  · exact ⟨torusBasisAMap q, s2bCollarOutPt_mem_model false q, rfl⟩
  · exact ⟨torusBasisBMap q, s2bCollarOutPt_mem_model true q, rfl⟩

theorem cdxUltra25_parallel_seam_subset_original_caps
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) :
    Set.range (extra05E_sub25_parBdry x).map ⊆
      ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
        Set.range (Qv.capSmooth m c).disc.framing := by
  rintro _ ⟨q, rfl⟩
  rcases x with ⟨k, ⟨i | i, h⟩⟩
  · let j := i.cast (hG_eq k)
    cases hk : S1.kind k j with
    | localFill =>
      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, j, hk] at h
    | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
      change (S1.t k).torusMap j (torusBasisAMap q) ∈ _
      rw [hA q]
      exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨extra05_capAIdx Qv m,
        (Qv.capSmooth m (extra05_capAIdx Qv m)).swarmParSubCap_range_subset
          sgn (extra05E_abs_eight_le_half hα) hρ0 hρ ⟨q.1, rfl⟩⟩⟩
  · let j := i.cast (hG_eq k)
    cases hk : S1.kind k j with
    | localFill =>
      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, j, hk] at h
    | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
      change (S1.t k).torusMap j (torusBasisBMap q) ∈ _
      rw [hB q]
      exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨extra05_capBIdx Qv m,
        (Qv.capSmooth m (extra05_capBIdx Qv m)).swarmParSubCap_range_subset
          sgn (extra05E_abs_neg_eight_le_half hα) hρ0 hρ ⟨q.1, rfl⟩⟩⟩

theorem cdxUltra25_parallel_seam_disj_stage1Ext
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) :
    Disjoint (Set.range (extra05E_sub25_parBdry x).map)
      (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) := by
  have hTor := cdxUltra25_parallel_seam_subset_own_torus x
  have hT : Set.range (extra05E_sub25_parBdry x).map ⊆ (S1.T x.1).stage.toThickened.thickening :=
    fun _ hp => S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨_, hTor hp⟩)
  have hCaps := cdxUltra25_parallel_seam_subset_original_caps x
  rw [Set.disjoint_left]
  intro z hz hObs
  rcases hObs with (hForeign | hLocal) | (hOwnCol | hForeignCol)
  · obtain ⟨⟨l, hl⟩, hMem⟩ := mem_iUnion.mp hForeign
    exact Set.disjoint_left.mp (S1.stage1_pw hl.symm) (hT hz) hMem
  · obtain ⟨l, hLocal⟩ := mem_iUnion.mp hLocal
    obtain ⟨j, hj⟩ := mem_iUnion.mp hLocal
    have hK := hKind l j
    cases hk : S1.kind l j with
    | localFill =>
      rw [hk] at hK hj
      exact Set.disjoint_left.mp hK.1 hj (Or.inr (hCaps hz))
    | parallelTorus => simp [hk] at hj
  · exact Set.disjoint_left.mp (S1.torus_own_collar x.1 (s2bParBranchTorusIdx x).2.1) (hTor hz) hOwnCol
  · obtain ⟨⟨l, hl⟩, hMem⟩ := mem_iUnion.mp hForeignCol
    exact Set.disjoint_left.mp (S1.torus_foreign_collar x.1 l hl.symm (s2bParBranchTorusIdx x).2.1)
      (hTor hz) hMem

theorem cdxUltra25_parallel_seam_disj_noCapBdy
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) :
    Disjoint (Set.range (extra05E_sub25_parBdry x).map)
      (v0Stage4Obs_noCapBdy Qv) := by
  have hTor := cdxUltra25_parallel_seam_subset_own_torus x
  let j := (s2bParBranchTorusIdx x).2.1
  refine Disjoint.union_right (Disjoint.union_right ((S1.t x.1).htor_K j |>.mono_left hTor) ?_) ?_
  · refine disjoint_iUnion_right.mpr fun l => ?_
    by_cases hl : l = x.1
    · subst l
      exact (S1.torus_own_collar x.1 j).mono_left hTor
    · exact (S1.torus_foreign_collar x.1 l (Ne.symm hl) j).mono hTor (Set.image_subset_range _ _)
  · exact disjoint_iUnion_right.mpr fun l => (hClear.2.1 l x.1 j).mono_left hTor

#print axioms cdxUltra25_parallel_seam_subset_own_torus
#print axioms cdxUltra25_parallel_seam_subset_original_caps
#print axioms cdxUltra25_parallel_seam_disj_stage1Ext
#print axioms cdxUltra25_parallel_seam_disj_noCapBdy

end Poincare4DModern.Core
