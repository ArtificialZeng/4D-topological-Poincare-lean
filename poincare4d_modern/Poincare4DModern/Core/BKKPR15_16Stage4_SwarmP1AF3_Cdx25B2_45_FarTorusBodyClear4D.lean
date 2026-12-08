import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61A_DescentCoreMargin4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_45_WideCarrierPatch4D

/-! Above a positive angular threshold beyond the whole B attaching
wall, the low torus foot avoids the actual fixed body, not just the
generic central core. Compactness gives an exterior normal reserve. -/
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




private theorem farFoot_no_A (θ : ℝ) (q : attachingRegion) :
    torusBasisAMap q ∉ cdxUltra25_lowDescentFoot θ := by
  intro h
  have hφ : 0 ≤ (torusThickInvPhi (torusBasisAMap q)) 0 := h.2.2
  have hInv := torusThickInv_leftInverse (θ := q.1.1.1)
    (φ := rotAngle2D ((1/8:ℝ)*(q.1.2 : Euc 2) 0) torusAntiE0)
    (v := rotAngle2D ((1/8:ℝ)*(q.1.2 : Euc 2) 1) torusBaseE0)
    (mem_sphere_zero_iff_norm.mp q.2)
    (by rw [norm_rotAngle2D,norm_torusAntiE0])
    (by rw [norm_rotAngle2D,norm_torusBaseE0])
  unfold torusBasisAMap at hφ
  rw [hInv.2.1,rotAngle2D_torusAntiE0] at hφ
  have hq0 : |(q.1.2 : Euc 2) 0| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (q.1.2 : Euc 2) (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
  have hcos : 0 < Real.cos ((1/8:ℝ)*(q.1.2 : Euc 2) 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hq0).1,Real.pi_gt_three],
      by linarith [(abs_le.mp hq0).2,Real.pi_gt_three]⟩
  simp at hφ
  linarith

private theorem farFoot_no_B {θ : ℝ} (hθ : 1/8 < Real.sin θ) (q : attachingRegion) :
    torusBasisBMap q ∉ cdxUltra25_lowDescentFoot θ := by
  intro h
  have hθ1 : (torusThickInvTheta (torusBasisBMap q)) 1 ≤ -Real.sin θ := h.2.1
  have hInv := torusThickInv_leftInverse
    (θ := rotAngle2D ((1/8:ℝ)*(q.1.2 : Euc 2) 0) torusAntiE0)
    (φ := q.1.1.1)
    (v := rotAngle2D ((1/8:ℝ)*(q.1.2 : Euc 2) 1) torusAntiE0)
    (by rw [norm_rotAngle2D,norm_torusAntiE0]) (mem_sphere_zero_iff_norm.mp q.2)
    (by rw [norm_rotAngle2D,norm_torusAntiE0])
  unfold torusBasisBMap at hθ1
  rw [hInv.1,rotAngle2D_torusAntiE0] at hθ1
  have hq0 : |(q.1.2 : Euc 2) 0| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (q.1.2 : Euc 2) (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
  have hn : |Real.sin ((1/8:ℝ)*(q.1.2 : Euc 2) 0)| ≤ 1/8 :=
    Real.abs_sin_le_abs.trans (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/8)]; linarith)
  simp at hθ1
  linarith [(abs_le.mp hn).2]

theorem cdx25B2_far_torus_foot_clear_body
    (B : CdxUltra25WideBodyData GN) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    {θ : ℝ} (hθ : 1/8 < Real.sin θ) :
    Disjoint ((S1.t k).torusMap j '' cdxUltra25_lowDescentFoot θ)
      (⋃ x, (B.branch x).bodyEnv) := by
  refine disjoint_iUnion_right.mpr fun x => ?_
  have hStage : (S1.t k).torusMap j '' cdxUltra25_lowDescentFoot θ ⊆
      (S1.T k).stage.toThickened.thickening := by
    rintro _ ⟨z,hz,rfl⟩
    rw [S1.stage1_thickening_eq]
    exact Or.inr (mem_iUnion.mpr ⟨j,z,hz.1,rfl⟩)
  by_cases hk : k = x.1
  · subst k
    let E := B.branch x
    rw [E.hBody_eq]
    refine Disjoint.union_right ?_ (disjoint_iUnion_right.mpr fun i => ((E.htor_lower i).symm.mono_left hStage))
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨p,hp,he⟩
    have hs := hStage ⟨z,hz,rfl⟩
    by_cases ho : (p.1 : Euc 2) ∈ OpenD2
    · exact Set.disjoint_left.mp E.hC_open_lower ⟨p,⟨ho,hp⟩,he⟩ hs
    · have hn : ‖(p.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun h => ho (mem_ball_zero_iff.mpr h))
      let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr hn⟩
      have hBdy : (s2bParBdry x).map q = (S1.t x.1).torusMap j z :=
        (E.C'.disc.agrees_boundary q).symm.trans he
      obtain ⟨k,⟨i,hi⟩⟩ := x
      rcases i with i|i
      · let j' := i.cast (sep.hG_eq k)
        have hMap : (S1.t k).torusMap j' (torusBasisAMap q) = (S1.t k).torusMap j z := hBdy
        have hMem := s2bCollarOutPt_mem_model false q
        by_cases hj : j' = j
        · subst j
          have heq := (S1.t k).htor_inj j' hMem hz.1 hMap
          change torusBasisAMap q = z at heq
          apply farFoot_no_A θ q
          rw [heq]
          exact hz
        · exact Set.disjoint_left.mp ((S1.t k).htor_pw hj) ⟨_,hMem,hMap⟩ ⟨_,hz.1,rfl⟩
      · let j' := i.cast (sep.hG_eq k)
        have hMap : (S1.t k).torusMap j' (torusBasisBMap q) = (S1.t k).torusMap j z := hBdy
        have hMem := s2bCollarOutPt_mem_model true q
        by_cases hj : j' = j
        · subst j
          have heq := (S1.t k).htor_inj j' hMem hz.1 hMap
          change torusBasisBMap q = z at heq
          apply farFoot_no_B hθ q
          rw [heq]
          exact hz
        · exact Set.disjoint_left.mp ((S1.t k).htor_pw hj) ⟨_,hMem,hMap⟩ ⟨_,hz.1,rfl⟩
  · exact ((B.branch x).hBody_clear_foreign_stage1 k hk).symm.mono_left hStage

theorem cdx25B2_far_torus_foot_body_margin
    (B : CdxUltra25WideBodyData GN) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    {θ : ℝ} (hθ : 1/8 < Real.sin θ) :
    ∃ e : ℝ, 0 < e ∧ Metric.thickening e (cdxUltra25_lowDescentFoot θ) ⊆
      (S1.t k).torusOpenDom j ∧
      Disjoint ((S1.t k).torusMap j '' Metric.thickening e (cdxUltra25_lowDescentFoot θ))
        (⋃ x, (B.branch x).bodyEnv) := by
  let Z := ⋃ x, (B.branch x).bodyEnv
  let U := (S1.t k).torusOpenDom j ∩ (S1.t k).torusMap j ⁻¹' Zᶜ
  have hU : IsOpen U := ((S1.t k).htor_cd j).continuousOn.isOpen_inter_preimage
    ((S1.t k).htor_open j) B.hBody_union_cl.isOpen_compl
  have hFoot : cdxUltra25_lowDescentFoot θ ⊆ U := fun z hz =>
    ⟨(S1.t k).htor_dom j hz.1,fun h => Set.disjoint_left.mp
      (cdx25B2_far_torus_foot_clear_body B k j hθ) ⟨z,hz,rfl⟩ h⟩
  obtain ⟨e,he,hSub⟩ := (cdxUltra25_lowDescentFoot_compact θ).exists_thickening_subset_open hU hFoot
  refine ⟨e,he,hSub.trans inter_subset_left,?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨z,hz,rfl⟩ h
  exact (hSub hz).2 h

#print axioms cdx25B2_far_torus_foot_clear_body
#print axioms cdx25B2_far_torus_foot_body_margin
end Pointwise
end Poincare4DModern.Core
