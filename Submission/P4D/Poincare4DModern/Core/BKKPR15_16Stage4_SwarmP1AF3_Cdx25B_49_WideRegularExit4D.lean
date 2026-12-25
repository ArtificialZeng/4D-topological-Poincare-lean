import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_48_CarrierTurnLift4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_DirectChildMeridianCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_39_MeridianExitLift4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact regular all-body-cleared annular exit on the direct wide branch.
The positive time in the previously constructed collar is exactly
three minus twice the annulus radial coordinate. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical


open private mer39Scale mer39PreApply from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_39_MeridianExitAnnulus4D

theorem cdx25B_exit_annulus_param {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/16)
    (z : Euc4) (hz : z ∈ cdx25B_annulus) :
    ∃ p : unitInterval × attachingRegion,
      (p.1 : ℝ) = 3-2*‖(euc4ToEuc2Prod z).1‖ ∧
      cdxUltra25_meridianExitAnnulusModel d z = cdxUltra25_wideExitRawFramed d p := by
  let R := ‖(euc4ToEuc2Prod z).1‖
  have hR1 : 1 ≤ R := hz.1
  have hR2 : R ≤ 3/2 := hz.2.1
  have hR : 0 < R := by linarith
  let u := R⁻¹ • (euc4ToEuc2Prod z).1
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    change R⁻¹ * R = 1
    exact inv_mul_cancel₀ hR.ne'
  let q : attachingRegion :=
    ⟨(⟨u,mem_closedBall_zero_iff.mpr hu.le⟩,⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr hz.2.2⟩),
      mem_sphere_zero_iff_norm.mpr hu⟩
  let a : unitInterval := ⟨3-2*R,by linarith,by linarith⟩
  have hzu : euc2ProdToEuc4 (R • u,q.1.2.1) = z := by
    change euc2ProdToEuc4 (R • (R⁻¹ • (euc4ToEuc2Prod z).1),(euc4ToEuc2Prod z).2) = z
    rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul,euc2ProdToEuc4_euc4ToEuc2Prod]
  let e := d*(3-2*R)
  have he0 : 0 ≤ e := mul_nonneg hd.le (by linarith)
  have he1 : e ≤ 1/16 := (mul_le_of_le_one_right hd.le (by linarith)).trans hd'
  refine ⟨(a,q),rfl,?_⟩
  calc
    cdxUltra25_meridianExitAnnulusModel d z =
        cdxUltra25_meridianExitAnnulusModel e (handleToEuc4 q.1) := by
      rw [← hzu]
      unfold cdxUltra25_meridianExitAnnulusModel handleToEuc4
      change extBasisModel4D true ((collarLinMap (3*d) ∘ mer39Scale (2/3)) (euc2ProdToEuc4 (R • u,q.1.2.1))) =
        extBasisModel4D true ((collarLinMap (3*e) ∘ mer39Scale (2/3)) (euc2ProdToEuc4 (u,q.1.2.1)))
      rw [mer39PreApply d R hR _ _ hu,← one_smul ℝ u,mer39PreApply e 1 zero_lt_one _ _ hu,one_smul]
      have hscalar : 1+d*(2*R-3) = 1+e*(2*1-3) := by dsimp [e]; ring
      rw [hscalar]
    _ = cdxUltra25_wideExitRawFramed e (1,q) := cdxUltra25_meridianExitAnnulus_inner he0 he1 q
    _ = cdxUltra25_wideExitRawFramed d (a,q) := by
      unfold cdxUltra25_wideExitRawFramed
      change torusThickMap _ _ ((1+1*e) • _) = torusThickMap _ _ ((1+(3-2*R)*d) • _)
      rw [show 1+1*e = 1+(3-2*R)*d by dsimp [e]; ring]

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



set_option maxHeartbeats 2500000 in
theorem cdx25B_wide_regular_exit
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g) :
    let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
    let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/16 ∧
      let L := F ∘ cdxUltra25_meridianExitAnnulusModel d
      let U := cdxUltra25_meridianExitAnnulusDom
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ L U ∧
      (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (L z) ∘ L) z)) ∧
      Set.InjOn L U ∧
      (∀ q : attachingRegion, L (handleToEuc4 q.1) = F (cdxUltra25_wideExitRawFramed d (1,q))) ∧
      (∀ q : attachingRegion, L (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) = ((B.branch x).bB j).map q) ∧
      Disjoint (L '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (L '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (L '' cdx25B_annulus) := by
  intro p F
  obtain ⟨d,hd,hd',H,hInj,hH,hH0,hBody,hBdy,hStage,hLocal,hOwn,hFor,hExact,hCr,hSmall,hSmall'⟩ :=
    cdxUltra25_direct_wide_meridian_collar B x j
  obtain ⟨hU,hSub,hCD,hBij,hLInj,hOut,hIn,hShell,hFixed,hSize,hSize'⟩ :=
    cdxUltra25_actual_wide_meridianExitAnnulus GN B x j hd hd'
  let L := F ∘ cdxUltra25_meridianExitAnnulusModel d
  have hRange : L '' cdx25B_annulus ⊆ Set.range H := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨q,_,hEq⟩ := cdx25B_exit_annulus_param hd hd' z hz
    exact ⟨q,by change H q = F (cdxUltra25_meridianExitAnnulusModel d z); rw [hH,hEq]⟩
  have hOpen : Disjoint (L '' cdx25B_openAnnulus) (⋃ y, (B.branch y).bodyEnv) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ h
    obtain ⟨q,hq,hEq⟩ := cdx25B_exit_annulus_param hd hd' z ⟨hz.1,hz.2.1.le,hz.2.2⟩
    apply hBody q (by rw [hq]; linarith [hz.2.1])
    change F (cdxUltra25_meridianExitAnnulusModel d z) ∈ _ at h
    rwa [hH,← hEq]
  have hOpenSub : L '' cdx25B_openAnnulus ⊆ Set.range H :=
    (image_mono (show cdx25B_openAnnulus ⊆ cdx25B_annulus from fun _ hz => ⟨hz.1,hz.2.1.le,hz.2.2⟩)).trans hRange
  refine ⟨d,hd,hd',hU,hSub,hCD,hBij,hLInj,hIn,hOut,?_,?_,hSize⟩
  · unfold cdxUltra25_directChildCarrierObs
    exact (((hOpen.union_right (disjoint_iUnion_right.mpr hStage |>.mono_left hOpenSub)).union_right
      (hLocal.mono_left hOpenSub)).union_right (hOwn.mono_left hOpenSub)).union_right
      ((disjoint_iUnion_right.mpr fun (l : {l : Qv.Q.S.κ // l ≠ x.1}) => hFor l.1 l.2).mono_left hOpenSub)
  · refine Disjoint.union_right (hFixed.mono_right ?_)
      ((disjoint_iUnion_right.mpr fun m => (hExact m).mono_right subset_union_right).mono_left hRange)
    intro y hy
    exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hy)))))))))

end Pointwise
#print axioms cdx25B_exit_annulus_param
#print axioms cdx25B_wide_regular_exit
end Poincare4DModern.Core
