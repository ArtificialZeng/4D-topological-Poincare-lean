import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_MeridianShrink4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! An actual selected meridian exit can be shrunk uniformly to miss
all foreign branch bodies and the other torus components of its own
branch. This does not remove the need to check its own neck and retained
base, or to extend the route to the dual sphere. -/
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
  {η η_cap η_pre2 η_sep η_tor η_branch η_arm η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W}


/-- The full B attaching region is separated quantitatively from the
puncture seam, in the original model coordinates. -/
theorem cdxUltra25_basisB_model_far (q : attachingRegion) :
    torusBasisBMap q ∈ modelPuncturedTorus4D ∧
    1 ≤ ‖torusThickInvTheta (torusBasisBMap q) - torusBaseE0‖^2 +
      ‖torusThickInvPhi (torusBasisBMap q) - torusBaseE0‖^2 := by
  let a : ℝ := (1/8 : ℝ) * (q.1.2 : Euc 2) 0
  let θ : BoundaryS1 := ⟨rotAngle2D a torusAntiE0, by
    rw [mem_sphere_zero_iff_norm,norm_rotAngle2D,norm_torusAntiE0]⟩
  let v : ClosedD2 := ⟨rotAngle2D ((1/8 : ℝ)*(q.1.2 : Euc 2) 1) torusAntiE0, by
    rw [mem_closedBall_zero_iff,norm_rotAngle2D,norm_torusAntiE0]⟩
  have ha : |a| ≤ 1/8 := by
    dsimp [a]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/8)]
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.1.2 : Euc 2) (0:Fin 2)).trans
      (mem_closedBall_zero_iff.mp q.1.2.2)
    linarith
  have hcos : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [abs_le.mp ha,Real.pi_gt_three],by linarith [abs_le.mp ha,Real.pi_gt_three]⟩
  have hcoord : (θ.1 - torusBaseE0) 0 = -(Real.cos a+1) := by
    simp [θ,torusBaseE0,rotAngle2D,torusAntiE0]; ring
  have hsq : 1 ≤ ‖θ.1 - torusBaseE0‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two, hcoord]
    simp only [Real.norm_eq_abs,sq_abs]
    nlinarith [sq_nonneg ((θ.1 - torusBaseE0) 1)]
  have hfar : 1 ≤ ‖θ.1 - torusBaseE0‖^2 + ‖(q.1.1 : Euc 2)-torusBaseE0‖^2 := by
    nlinarith [sq_nonneg ‖(q.1.1 : Euc 2)-torusBaseE0‖]
  constructor
  · refine ⟨((θ,⟨q.1.1.1,q.2⟩),v),⟨?_, trivial⟩,rfl⟩
    change (1/16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖^2 + ‖(q.1.1 : Euc 2)-torusBaseE0‖^2
    exact (by norm_num : (1/16 : ℝ) ≤ 1).trans hfar
  · change 1 ≤ ‖torusThickInvTheta (torusThickMap θ.1 q.1.1.1 v.1)-torusBaseE0‖^2 +
      ‖torusThickInvPhi (torusThickMap θ.1 q.1.1.1 v.1)-torusBaseE0‖^2
    obtain ⟨hθ,hφ,_⟩ := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp q.2) (mem_closedBall_zero_iff.mp v.2)
    rwa [hθ,hφ]

theorem cdxUltra25_selected_wide_meridian_exit_clear_foreign
    (B : CdxUltra25WideBodyDataGen η_body GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g) :
    let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
    let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/16 ∧
      ∀ u : unitInterval × attachingRegion,
        (∀ y, y ≠ x → F (cdxUltra25_wideExitRawFramed d u) ∉ (B.branch y).bodyEnv) ∧
        (∀ k : Fin (B.branch x).g, k ≠ j →
          F (cdxUltra25_wideExitRawFramed d u) ∉
            (GN.glued ⟨x,(B.branch x).puncEquiv k⟩).torusMap (B.branch x).ρ_x '' modelPuncturedTorus4D) := by
  dsimp only
  let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
  let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
  let T (k : Fin (B.branch x).g) : Set M :=
    (GN.glued ⟨x,(B.branch x).puncEquiv k⟩).torusMap (B.branch x).ρ_x '' modelPuncturedTorus4D
  let Z₁ := ⋃ y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y ≠ x}, (B.branch y.1).bodyEnv
  let Z₂ := ⋃ k : {k : Fin (B.branch x).g // k ≠ j}, T k.1
  have hZ₁ : IsClosed Z₁ := (B.hBody_lf.comp_injective Subtype.val_injective).isClosed_iUnion
    fun y => (B.branch y.1).hBody_cpt.isClosed
  have hZ₂ : IsClosed Z₂ := isClosed_iUnion_of_finite fun k => by
    let q : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv k.1⟩
    have hρ := ((B.branch x).hρx_le k.1).trans (GN.hρcap_le_max q)
    exact (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((GN.glued q).htor_cd (B.branch x).hρx0 hρ).continuousOn.mono
        ((GN.glued q).htor_dom (B.branch x).hρx0 hρ))).isClosed
  have hSub : Set.range (F ∘ torusBasisBMap) ⊆ T j := by
    rintro _ ⟨q,rfl⟩
    refine ⟨torusBasisBMap q,(cdxUltra25_basisB_model_far q).1,?_⟩
    exact (GN.glued p).hbasisB_eq (B.branch x).hρx0
      (((B.branch x).hρx_le j).trans (GN.hρcap_le_max p)) q
  have hTsub : T j ⊆ (B.branch x).bodyEnv := by
    rw [(B.branch x).hBody_eq]
    exact (Set.subset_iUnion T j).trans subset_union_right
  have hDisj : Disjoint (Set.range (F ∘ torusBasisBMap)) (Z₁ ∪ Z₂) := by
    refine Disjoint.union_right ?_ ?_
    · exact disjoint_iUnion_right.mpr fun y => (B.hBody_pw y.2.symm).mono_left (hSub.trans hTsub)
    · exact disjoint_iUnion_right.mpr fun k => ((B.branch x).htor_pw k.2.symm).mono_left hSub
  obtain ⟨d,hd0,hd,hAvoid⟩ := cdxUltra25_wide_framed_exit_shrink_closed F
    (W.regular p (GN.glued p).sgnV1).1.continuousOn (Z₁ ∪ Z₂) (hZ₁.union hZ₂) hDisj
  refine ⟨d,hd0,hd,fun u => ⟨?_,?_⟩⟩
  · intro y hy hz
    exact hAvoid u (Or.inl (mem_iUnion.mpr ⟨⟨y,hy⟩,hz⟩))
  · intro k hk hz
    exact hAvoid u (Or.inr (mem_iUnion.mpr ⟨⟨k,hk⟩,hz⟩))

#print axioms cdxUltra25_basisB_model_far
#print axioms cdxUltra25_selected_wide_meridian_exit_clear_foreign
end Poincare4DModern.Core
