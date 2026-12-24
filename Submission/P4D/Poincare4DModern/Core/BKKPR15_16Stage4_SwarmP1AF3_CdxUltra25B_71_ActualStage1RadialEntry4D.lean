import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_70_ActualDistinctHitPushDown4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SymContractGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The target's extended zero-sheet actually enters the solid
Stage-1 torus across its attaching circle. The sign is the negative
radial derivative of the true collar transition, not a model-only
assumption. This describes a specific local destination for the
distinct-sheet push-down; the subsequent transverse-body surgery
must remove that new Stage-1 intersection. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

section Local
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K}
  {D : SmoothCap4D b} {F : Euc4 → M} {V : Set Euc4} {isB : Bool}

/-- Every radial continuation through an original attaching-circle
point goes into the actual compact punctured-torus chart, for a
strictly positive interval. This works for both basis types. -/
theorem cdxUltra25B_radial_zeroSheet_enters_torus
    (tr : S2BCollarTransition F V D isB)
    (θ : Euc2) (hθ : ‖θ‖ = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ →
      D.zeroSheetPush ((1+e) • θ) ∈ F '' modelPuncturedTorus4D := by
  let z0 : Euc4 := zeroLocPush θ
  let L : ℝ → Euc4 := fun t => (1+t) • z0
  let g : Euc4 → ℝ := fun z => ‖torusThickInvV (tr.H z)‖^2 - 1
  let q : Euc4 → ℝ := fun z => ‖torusThickInvTheta (tr.H z)-torusBaseE0‖^2 +
    ‖torusThickInvPhi (tr.H z)-torusBaseE0‖^2
  have hFst : euc4FstCLM z0 = θ := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (θ,0))).1 = θ
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hSnd : euc4SndCLM z0 = 0 := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (θ,0))).2 = 0
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hz : z0 ∈ s2bAttachingCompact := by
    exact ⟨hFst ▸ hθ,hSnd ▸ (by simp : ‖(0:Euc2)‖ ≤ 1)⟩
  have hzW := tr.hAtt_sub hz
  have hL_zero : L 0 = z0 := by simp [L]
  have hLc : Continuous L := (continuous_const.add continuous_id).smul continuous_const
  let p : attachingRegion := ⟨(⟨θ,mem_closedBall_zero_iff.mpr hθ.le⟩,
    ⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr hθ⟩
  have hz_p : handleToEuc4 p.1 = z0 := rfl
  have hH0 := tr.hH_att p
  rw [hz_p] at hH0
  have hAnti : ‖torusAntiE0-torusBaseE0‖ = 2 := by
    have he : torusAntiE0-torusBaseE0 = (-2:ℝ) • torusBaseE0 := by
      ext i; fin_cases i <;> norm_num [torusAntiE0,torusBaseE0]
    rw [he,norm_smul,norm_torusBaseE0]; norm_num
  have hb (v : Euc2) (hv : ‖v‖ = 1) (i : Fin 2) : |v i| < 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_eq hv).trans_lt (by norm_num)
  have hg0q : g z0 = 0 ∧ (1/16:ℝ) < q z0 := by
    cases isB
    ·
      have he : tr.H z0 = torusThickMap θ torusAntiE0 torusBaseE0 := by
        simpa [torusBasisAMap,p,rotAngle2D_zero] using hH0
      obtain ⟨h1,h2,h3,_⟩ := torusThickInv_leftInverse_open hθ norm_torusAntiE0
        (hb torusBaseE0 norm_torusBaseE0 0) (hb torusBaseE0 norm_torusBaseE0 1)
      dsimp only [g,q]
      rw [he,h1,h2,h3,norm_torusBaseE0,hAnti]
      constructor <;> nlinarith [sq_nonneg ‖θ-torusBaseE0‖]
    ·
      have he : tr.H z0 = torusThickMap torusAntiE0 θ torusAntiE0 := by
        simpa [torusBasisBMap,p,rotAngle2D_zero] using hH0
      obtain ⟨h1,h2,h3,_⟩ := torusThickInv_leftInverse_open norm_torusAntiE0 hθ
        (hb torusAntiE0 norm_torusAntiE0 0) (hb torusAntiE0 norm_torusAntiE0 1)
      dsimp only [g,q]
      rw [he,h1,h2,h3,norm_torusAntiE0,hAnti]
      constructor <;> nlinarith [sq_nonneg ‖θ-torusBaseE0‖]
  have hDom : MapsTo tr.H tr.W_col torusThickOpenDom := fun _ hz' =>
    tr.hV_sub_dom (tr.hH_mapsTo hz')
  have hV_cd : ContDiffOn ℝ ∞ (fun z => torusThickInvV (tr.H z)) tr.W_col :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp tr.hH_cd hDom
  have hTh_cd : ContDiffOn ℝ ∞ (fun z => torusThickInvTheta (tr.H z)) tr.W_col :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).comp tr.hH_cd hDom
  have hPh_cd : ContDiffOn ℝ ∞ (fun z => torusThickInvPhi (tr.H z)) tr.W_col :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp tr.hH_cd hDom
  have hsq : ContDiff ℝ ∞ (fun v : Euc2 => ‖v‖^2) := by
    have he : (fun v : Euc2 => ‖v‖^2) = fun v => @inner ℝ Euc2 _ v v := by
      funext v; exact (real_inner_self_eq_norm_sq v).symm
    rw [he]; exact contDiff_id.inner ℝ contDiff_id
  have hg_cd : ContDiffOn ℝ ∞ g tr.W_col :=
    (hsq.comp_contDiffOn hV_cd).sub contDiffOn_const
  have hq_cd : ContDiffOn ℝ ∞ q tr.W_col :=
    (hsq.comp_contDiffOn (hTh_cd.sub contDiffOn_const)).add
      (hsq.comp_contDiffOn (hPh_cd.sub contDiffOn_const))
  have hgD := (hg_cd.contDiffAt (tr.hW_open.mem_nhds hzW)).differentiableAt (by simp)
  have hLd : HasDerivAt L z0 0 := by
    simpa [L] using ((hasDerivAt_id (0:ℝ)).const_add (1:ℝ)).smul_const z0
  have hGd : HasDerivAt (g ∘ L) (fderiv ℝ g z0 z0) 0 := by
    have h := hgD.hasFDerivAt
    rw [← hL_zero] at h
    have h' := h.comp_hasDerivAt 0 hLd
    simpa only [hL_zero] using h'
  have hNeg : fderiv ℝ g z0 z0 < 0 := by
    have h := tr.hRad_neg z0 hz
    rw [hFst] at h
    exact h
  have hSlope := hGd.tendsto_slope_zero_right.eventually (isOpen_Iio.mem_nhds hNeg)
  have hInside : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), g (L t) < 0 := by
    filter_upwards [hSlope,self_mem_nhdsWithin] with t ht htpos
    have ht0 : 0 < t := htpos
    change t⁻¹ * (g (L (0+t))-g (L 0)) < 0 at ht
    rw [zero_add,hL_zero,hg0q.1,sub_zero] at ht
    exact neg_of_mul_neg_right ht (inv_nonneg.mpr ht0.le)
  have hW : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), L t ∈ tr.W_col :=
    hLc.continuousAt.eventually (tr.hW_open.mem_nhds (hL_zero.symm ▸ hzW))
  have hQ : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), (1/16:ℝ) < q (L t) := by
    have hq := (hq_cd.contDiffAt (tr.hW_open.mem_nhds hzW)).continuousAt
    have hqL : ContinuousAt (q ∘ L) 0 := by
      exact hq.comp_of_eq hLc.continuousAt hL_zero
    apply hqL.eventually
    exact isOpen_Ioi.mem_nhds (show (1/16:ℝ) < q (L 0) by rw [hL_zero]; exact hg0q.2)
  have hBoth : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      L t ∈ tr.W_col ∧ g (L t) < 0 ∧ (1/16:ℝ) < q (L t) :=
    (hW.filter_mono nhdsWithin_le_nhds).and (hInside.and (hQ.filter_mono nhdsWithin_le_nhds))
  obtain ⟨δ,hδ,hδsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hBoth
  refine ⟨δ,hδ,?_⟩
  intro e he heδ
  obtain ⟨hEW,hEg,hEq⟩ := hδsub ⟨he,heδ⟩
  have hv : ‖torusThickInvV (tr.H (L e))‖ ≤ 1 := by
    dsimp [g] at hEg
    nlinarith [norm_nonneg (torusThickInvV (tr.H (L e)))]
  have hT : tr.H (L e) ∈ modelPuncturedTorus4D :=
    mem_modelPuncturedTorus4D_of_torusThickInv (hDom hEW) hv hEq.le
  have hL : L e = zeroLocPush ((1+e) • θ) := by
    unfold L z0 zeroLocPush
    change (1+e) • euc2ProdToEuc4CLM (θ,0) =
      euc2ProdToEuc4CLM ((1+e) • θ,0)
    rw [← map_smul]; simp
  exact ⟨_,hT,by rw [tr.hGH _ hEW,hL]; rfl⟩

end Local

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- The actual input already supplies this collar-entry geometry,
with no extra transition hypothesis and without a Case-A restriction. -/
theorem cdxUltra25B_actual_target_radial_entry
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (θ : Euc2) (hθ : ‖θ‖ = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ →
      (G.C y).zeroSheetPush ((1+e) • θ) ∈ (S1.T y.1).stage.toThickened.thickening := by
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  obtain ⟨tr⟩ := s2b_exists_parBranch_collarTransition G V y
  obtain ⟨δ,hδ,hIn⟩ := cdxUltra25B_radial_zeroSheet_enters_torus tr θ hθ
  refine ⟨δ,hδ,?_⟩
  intro e he heδ
  rw [S1.stage1_thickening_eq y.1]
  exact Or.inr (mem_iUnion.mpr ⟨(s2bParBranchTorusIdx y).2.1,hIn e he heδ⟩)

end Actual

#print axioms cdxUltra25B_radial_zeroSheet_enters_torus
#print axioms cdxUltra25B_actual_target_radial_entry
end Poincare4DModern.Core
