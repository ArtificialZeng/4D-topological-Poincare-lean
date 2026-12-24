import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_29_ReservedOriginalBody4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_10A_CloseChildAPiece2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Uniform compact normal corridors, independent of the precise selected
longitude angle. A single core-free positive horizontal floor and a
terminal slab avoid all generic cores at the full B outer boundary.
Compactness then provides a common radial threshold, before the shell
widths are selected. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep}

omit [SecondCountableTopology M] in
/-- A radial collar over any compact normal set may be chosen uniformly
against a closed obstacle missing its outer boundary trace. -/
theorem cdx25p1_compact_normal_band_clear_closed
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (D : SmoothCap4D b) (C : Set ClosedD2) (hC : IsCompact C)
    (Z : Set M) (hZ : IsClosed Z)
    (hOuter : Disjoint (D.disc.framing ''
      {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ p.2 ∈ C}) Z)
    {a : ℝ} (ha : a < 1) :
    ∃ b₀ : ℝ, a ≤ b₀ ∧ b₀ < 1 ∧
      Disjoint (D.disc.framing '' {p : StandardHandle |
        b₀ ≤ ‖(p.1 : Euc 2)‖ ∧ p.2 ∈ C}) Z := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let B : Set StandardHandle := D.disc.framing ⁻¹' Z ∩ Prod.snd ⁻¹' C
  have hBcl : IsClosed B := (hZ.preimage D.disc.framing.continuous).inter
    (hC.isClosed.preimage continuous_snd)
  have hBr (p : StandardHandle) (hp : p ∈ B) : ‖(p.1 : Euc 2)‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) ?_
    intro he
    exact Set.disjoint_left.mp hOuter ⟨p,⟨he,hp.2⟩,rfl⟩ hp.1
  by_cases hne : B.Nonempty
  · obtain ⟨p,hp,hmax⟩ := hBcl.isCompact.exists_isMaxOn hne
      ((continuous_subtype_val.comp continuous_fst).norm.continuousOn :
        ContinuousOn (fun q : StandardHandle => ‖(q.1 : Euc 2)‖) B)
    let b₀ := max a ((‖(p.1 : Euc 2)‖ + 1)/2)
    refine ⟨b₀,le_max_left _ _,max_lt ha (by linarith [hBr p hp]),?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨q,hq,rfl⟩ hqZ
    have hle : ‖(q.1 : Euc 2)‖ ≤ ‖(p.1 : Euc 2)‖ := hmax (show q ∈ B from ⟨hqZ,hq.2⟩)
    have hge : (‖(p.1 : Euc 2)‖ + 1)/2 ≤ ‖(q.1 : Euc 2)‖ :=
      (le_max_right _ _).trans hq.1
    linarith [hBr p hp]
  · refine ⟨a,le_rfl,ha,?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨q,hq,rfl⟩ hqZ
    exact hne ⟨q,⟨hqZ,hq.2⟩⟩

omit [SecondCountableTopology M] in
private lemma cdx25p1_parent_axial_core
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (sgn : Bool) {o ρ : ℝ}
    (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (pw q : StandardHandle)
    (hpw2 : (pw.2 : Euc 2) = 0)
    (hq1 : (q.1 : Euc 2) = swarmPuncDiskDiffeo2D.toEquiv pw.1.1)
    (hq2 : (q.2 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), o]) :
    (C.swarmParSubCap sgn ho hρ0 hρ).disc.framing pw = C.disc.framing q := by
  change C.disc.framing _ = C.disc.framing q
  congr 1; apply Prod.ext
  · exact Subtype.ext hq1.symm
  · apply Subtype.ext; rw [hq2]; ext i; fin_cases i <;> simp [hpw2]

private lemma cdx25p1_generic_boundary_core_parent
    (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (w : ClosedD2) (hw1 : ‖(w : Euc 2)‖ = 1) :
    let l_z := r2bChildATargetLabel sep z
    let j' := (Sum.elim id id z.2.1).cast (sep.hG_eq z.1)
    let α_z := S1.parTorusAlpha z.1 j' z.2.2
    let o_z : ℝ := if z.2.1.isRight then -(8 * α_z) else 8 * α_z
    ∃ q : StandardHandle,
      (q.1 : Euc 2) = swarmPuncDiskDiffeo2D.toEquiv w.1 ∧
      (q.2 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), o_z] ∧
      (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ ∧
      (G.C z).disc.core w =
        if z.2.1.isRight then (sep.M_B1 l_z).disc.framing q
        else (sep.M_A1 l_z).disc.framing q := by
  intro l_z j' α_z o_z
  have hw_rcol : G.r_col z ≤ ‖(w : Euc 2)‖ := (G.hr_col z).2.le.trans hw1.ge
  have hw_half : (1/2 : ℝ) ≤ ‖(w : Euc 2)‖ := by linarith
  let hb_z := S1.parTorus_bounds z.1 j' z.2.2
  let q : StandardHandle :=
    (⟨swarmPuncDiskDiffeo2D.toEquiv w.1, by
        rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp w.2⟩,
     ⟨WithLp.toLp 2 ![(0 : ℝ), o_z], by
        rw [mem_closedBall_zero_iff]
        have hoz : |o_z| ≤ 1 / 2 := by
          dsimp only [o_z]; cases z.2.1.isRight
          · exact extra05E_abs_eight_le_half hb_z.1
          · exact extra05E_abs_neg_eight_le_half hb_z.1
        have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), o_z] : Euc 2)‖ ^ 2 = |o_z| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), o_z] : Euc 2), abs_nonneg o_z]⟩)
  have hqge : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := by
    change (1 / 2 : ℝ) ≤ ‖swarmPuncDiskDiffeo2D.toEquiv w.1‖
    rwa [norm_swarmPuncDiskDiffeo2D]
  refine ⟨q, rfl, rfl, hqge, ?_⟩
  let pw : StandardHandle := (w, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hGcol := r2b_C_opp_collar_eq_Mcap_parSubCap sep G z pw hw_rcol hw_half
  change (G.C z).disc.framing pw = _
  rw [hGcol]
  rcases Bool.eq_false_or_eq_true z.2.1.isRight with hzr | hzr
  · simp only [hzr, ↓reduceIte]
    exact cdx25p1_parent_axial_core
      (sep.M_B1 (S1.parTorusLabel z.1 ((Sum.elim id id z.2.1).cast (sep.hG_eq z.1)) z.2.2))
      (S1.parTorusSgn z.1 j' z.2.2) (extra05E_abs_neg_eight_le_half hb_z.1) hb_z.2.1 hb_z.2.2
      pw q rfl rfl (by simp [q, o_z, hzr, α_z, j'])
  · simp only [hzr, Bool.false_eq_true, ↓reduceIte]
    exact cdx25p1_parent_axial_core
      (sep.M_A1 (S1.parTorusLabel z.1 ((Sum.elim id id z.2.1).cast (sep.hG_eq z.1)) z.2.2))
      (S1.parTorusSgn z.1 j' z.2.2) (extra05E_abs_eight_le_half hb_z.1) hb_z.2.1 hb_z.2.2
      pw q rfl rfl (by simp [q, o_z, hzr, α_z, j'])

/-- All full B boundary contacts with generic cores are axial at a
same-parent B branch. This rules out contacts over a compact normal set
missing those finitely many axial offsets. -/
theorem cdx25p1_B_normal_trace_clear_generic_cores
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (m : Qv.Q.S.κ) (C : Set ClosedD2)
    (hAxis : ∀ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      r2bChildATargetLabel sep z = m → z.2.1.isRight = true →
      ∀ v ∈ C, (v : Euc 2) 0 = 0 →
        (v : Euc 2) 1 ≠ -(8 * S1.parTorusAlpha (s2bParBranchTorusIdx z).1
          (s2bParBranchTorusIdx z).2.1 (s2bParBranchTorusIdx z).2.2)) :
    Disjoint ((sep.M_B1 m).disc.framing ''
      {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ p.2 ∈ C})
      (⋃ z, Set.range (G.C z).disc.core) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p,⟨hp1,hpC⟩,rfl⟩ h
  obtain ⟨z,⟨w,hw⟩⟩ := mem_iUnion.mp h
  have hWall : (sep.M_B1 m).disc.framing p ∈ v0AllCapBdy Qv := by
    let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr hp1⟩
    exact mem_iUnion.mpr ⟨m,Or.inr ⟨q,((sep.M_B1 m).disc.agrees_boundary q).symm⟩⟩
  have hWall' : (sep.M_B1 m).disc.framing p ∈ s2bZopen Qv S1 :=
    Or.inl (Or.inr (Or.inl (Or.inr hWall)))
  have hw1 : ‖(w : Euc 2)‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.mp w.2) (le_of_not_gt fun hlt => ?_)
    exact G.open_disj z w (mem_ball_zero_iff.mpr hlt) (hw ▸ hWall')
  let l := r2bChildATargetLabel sep z
  obtain ⟨q,_,hq2,hqhalf,hqeq⟩ :=
    cdx25p1_generic_boundary_core_parent (G := G) z w hw1
  have hpHalf : (1/2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := by linarith
  have hChartB (l' : Qv.Q.S.κ) (t : StandardHandle)
      (ht : (1/2 : ℝ) ≤ ‖(t.1 : Euc 2)‖) :
      (sep.M_B1 l').disc.framing t ∈ (Qv.Q.cornerChart l').chart.imgBall := by
    rw [sep.validMB1.hCollar l' t ht]
    exact (Qv.Q.cornerChart l').chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l').scale_four.le
      ⟨_,(Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨t,rfl⟩))),rfl⟩
  have hpChart := hChartB m p hpHalf
  rcases Bool.eq_false_or_eq_true z.2.1.isRight with hz | hz
  · simp only [hz, ↓reduceIte] at hqeq hq2
    change (G.C z).disc.core w = (sep.M_B1 l).disc.framing q at hqeq
    by_cases hl : l = m
    · have he := hqeq.symm.trans hw
      rw [hl] at he
      have he' : (r2bChildAMOppCap sep m false).disc.framing q =
          (r2bChildAMOppCap sep m false).disc.framing p := he
      have hqp := r2b_10a_Mopp_outer_inj sep m false hqhalf hpHalf
        (by simp) (by simp) he'
      have hnormal : (p.2 : Euc 2) = (q.2 : Euc 2) := congrArg (fun t : StandardHandle => (t.2 : Euc 2)) hqp.symm
      rw [hq2] at hnormal
      apply hAxis z hl hz p.2 hpC
      · rw [hnormal]; rfl
      · rw [hnormal]; rfl
    · exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hl)
        ((hqeq.symm.trans hw) ▸ hChartB l q hqhalf) hpChart
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hqeq
    change (G.C z).disc.core w = (sep.M_A1 l).disc.framing q at hqeq
    have hqChart : (sep.M_A1 l).disc.framing q ∈ (Qv.Q.cornerChart l).chart.imgBall := by
      rw [sep.hMA1_collar l q hqhalf]
      exact outCaps.toF3S2.capA_outer_mem_imgBall l q hqhalf
    by_cases hl : l = m
    · have he := hqeq.symm.trans hw
      rw [hl,sep.hMA1_collar m q hqhalf,sep.validMB1.hCollar m p hpHalf,
        ← outCaps.toF3S2.clean.capB_outer_eq m p hpHalf] at he
      exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB m)
        ⟨q,hqhalf,rfl⟩ ⟨p,he.symm⟩
    · exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hl)
        ((hqeq.symm.trans hw) ▸ hqChart) hpChart

#print axioms cdx25p1_compact_normal_band_clear_closed
#print axioms cdx25p1_B_normal_trace_clear_generic_cores
end Poincare4DModern.Core
