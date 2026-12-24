import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_39_SeamObstacleReserve4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A uniform two-sided product neighborhood of the actual seam in
the native chart, with body, sphere and fixed obstacle clearance. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
section Pointwise
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}



theorem cdx25B2_prod_box_subset_open
    (a : Euc 2) {V : Set Euc4} (hV : IsOpen V)
    (hDisc : euc2ProdToEuc4 '' ({a} ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ V) :
    ∃ d : ℝ, 0 < d ∧
      euc2ProdToEuc4 '' (Metric.closedBall a d ×ˢ Metric.closedBall (0 : Euc 2) (1+d)) ⊆ V := by
  let K₀ := euc2ProdToEuc4 '' ({a} ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hK : IsCompact K₀ :=
    (isCompact_singleton.prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨e,he,hSub⟩ := hK.exists_thickening_subset_open hV hDisc
  let d := e/4
  have hd : 0 < d := by positivity
  refine ⟨d,hd,?_⟩
  rintro _ ⟨⟨p,v⟩,⟨hp,hv⟩,rfl⟩
  apply hSub
  have hp' := mem_closedBall.mp hp
  rw [dist_eq_norm] at hp'
  have hv' := mem_closedBall_zero_iff.mp hv
  obtain ⟨w,hw,hdv⟩ : ∃ w : Euc 2, ‖w‖ ≤ 1 ∧ ‖v-w‖ ≤ d := by
    by_cases h : ‖v‖ ≤ 1
    · exact ⟨v,h,by simp [hd.le]⟩
    · have hn : 1 < ‖v‖ := lt_of_not_ge h
      let w := ‖v‖⁻¹ • v
      have hw : ‖w‖ = 1 := by
        dsimp [w]
        rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (by positivity)]
      refine ⟨w,hw.le,?_⟩
      have heq : v-w = (‖v‖-1) • w := by
        dsimp [w]
        rw [sub_smul,one_smul,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
      rw [heq,norm_smul,Real.norm_of_nonneg (by linarith),hw,mul_one]
      linarith
  refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (a,w),⟨(a,w),
    ⟨rfl,mem_closedBall_zero_iff.mpr hw⟩,rfl⟩,?_⟩
  rw [dist_eq_norm]
  have hh := norm_euc2ProdToEuc4_sub_le p v a w
  dsimp [d] at hp' hdv
  linarith

theorem cdx25B2_native_seam_clear_box
    (B : CdxUltra25WideBodyData GN) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (j : Fin (S1.C k).g) (z : BoundaryS1)
    {U : Set Euc4} (hU : IsOpen U)
    (hRet : cdx25B_nativeRetProduct (S1 := S1) k 1 ⊆ U)
    (hCd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ ((S1.B.base k).F (S1.ρ k)) U)
    {Room : Set M} (hRoom : IsOpen Room)
    (hStageRoom : (S1.T k).stage.toThickened.thickening ⊆ Room) :
    let a := (S1.C k).u j+(S1.δ k).1 j • z.1
    ∃ d : ℝ, 0 < d ∧
      let D := euc2ProdToEuc4 '' (Metric.closedBall a d ×ˢ Metric.closedBall (0 : Euc 2) (1+d))
      D ⊆ U ∧
      (S1.B.base k).F (S1.ρ k) '' D ⊆ Room ∧
      Disjoint ((S1.B.base k).F (S1.ρ k) '' D) (cdx25B2_seamFixedObs B k Sph) := by
  intro a
  let F := (S1.B.base k).F (S1.ρ k)
  let Z := cdx25B2_seamFixedObs B k Sph
  let V := U ∩ F ⁻¹' (Room ∩ Zᶜ)
  have hV : IsOpen V := hCd.continuousOn.isOpen_inter_preimage hU
    (hRoom.inter (cdx25B2_seamFixedObs_closed B k Sph hFull).isOpen_compl)
  have hδ := (S1.C k).size_pos (S1.δ k)
  have hz := norm_eq_one_of_boundaryS1 z
  have ha_dist : ‖a-(S1.C k).u j‖ = (S1.δ k).1 j := by
    dsimp [a]
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (hδ j).le,hz,mul_one]
  have ha1 : ‖a‖ ≤ 1 := by
    calc
      ‖a‖ ≤ ‖(S1.C k).u j‖ + ‖(S1.δ k).1 j • z.1‖ := norm_add_le _ _
      _ = ‖(S1.C k).u j‖+(S1.δ k).1 j := by
        rw [norm_smul,Real.norm_of_nonneg (hδ j).le,hz,mul_one]
      _ ≤ 1 := by linarith [(S1.C k).size_half (S1.δ k) j]
  have haRet (l : Fin (S1.C k).g) : (S1.δ k).1 l ≤ ‖a-(S1.C k).u l‖ := by
    by_cases hl : l = j
    · subst l; exact ha_dist.ge
    · have hh := norm_add_le ((S1.C k).u j-a) (a-(S1.C k).u l)
      rw [sub_add_sub_cancel,show ‖(S1.C k).u j-a‖ = (S1.δ k).1 j by
        rw [norm_sub_rev,ha_dist]] at hh
      linarith [(S1.C k).size_gap (S1.δ k) (Ne.symm hl)]
  have hDisc : euc2ProdToEuc4 '' ({a} ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ V := by
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    have hu' : u = a := hu
    subst u
    refine ⟨hRet ⟨(a,v),⟨⟨ha1,haRet⟩,hv⟩,rfl⟩,?_⟩
    refine ⟨hStageRoom ?_,cdx25B2_native_seam_disk_clear B k Sph probe hClear j z v
      (mem_closedBall_zero_iff.mp hv)⟩
    rw [S1.stage1_thickening_eq]
    let p : StandardHandle := (⟨a,mem_closedBall_zero_iff.mpr ha1⟩,⟨v,hv⟩)
    exact Or.inl ⟨handleToEuc4 p,⟨p,haRet,rfl⟩,rfl⟩
  obtain ⟨d,hd,hD⟩ := cdx25B2_prod_box_subset_open a hV hDisc
  refine ⟨d,hd,hD.trans inter_subset_left,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (hD hp).2.1
  · rw [Set.disjoint_left]
    rintro _ ⟨p,hp,rfl⟩ hZ
    exact (hD hp).2.2 hZ

#print axioms cdx25B2_prod_box_subset_open
#print axioms cdx25B2_native_seam_clear_box
end Pointwise
end Poincare4DModern.Core
