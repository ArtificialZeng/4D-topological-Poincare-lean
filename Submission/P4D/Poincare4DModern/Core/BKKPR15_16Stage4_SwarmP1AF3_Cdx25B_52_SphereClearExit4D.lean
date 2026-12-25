import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_51_DirectMeridianBudget4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Compact extra obstacles can be added to the actual wide departure
after the sphere is selected. Positive-time body clearance and full
framed seam are preserved by shortening the radial exit. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical



open private mer39Scale mer39PreApply from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_39_MeridianExitAnnulus4D

theorem cdx25B_exit_annulus_of_param {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/16)
    (p : unitInterval × attachingRegion) :
    let R := (3-(p.1 : ℝ))/2
    let z := euc2ProdToEuc4 (R • p.2.1.1.1,p.2.1.2.1)
    z ∈ cdx25B_annulus ∧
    ((0 : ℝ) < (p.1 : ℝ) → z ∈ cdx25B_openAnnulus) ∧
    cdxUltra25_meridianExitAnnulusModel d z = cdxUltra25_wideExitRawFramed d p := by
  intro R z
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [p.1.2.2]
  have hR2 : R ≤ 3/2 := by dsimp [R]; linarith [p.1.2.1]
  have hR : 0 < R := by linarith
  have hz := cdx25B2_param_mem hR1 hR2 p.2
  have hnorm : ‖(euc4ToEuc2Prod z).1‖ = R := by
    dsimp [z]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg hR.le,
      mem_sphere_zero_iff_norm.mp p.2.2,mul_one]
  refine ⟨hz,fun h => ⟨hz.1,by rw [hnorm]; dsimp [R]; linarith,hz.2.2⟩,?_⟩
  let e := d*(p.1 : ℝ)
  have he0 : 0 ≤ e := mul_nonneg hd.le p.1.2.1
  have he1 : e ≤ 1/16 := (mul_le_of_le_one_right hd.le p.1.2.2).trans hd'
  calc
    cdxUltra25_meridianExitAnnulusModel d z =
      cdxUltra25_meridianExitAnnulusModel e (handleToEuc4 p.2.1) := by
      unfold z cdxUltra25_meridianExitAnnulusModel handleToEuc4
      change extBasisModel4D true ((collarLinMap (3*d) ∘ mer39Scale (2/3))
        (euc2ProdToEuc4 (R • p.2.1.1.1,p.2.1.2.1))) =
        extBasisModel4D true ((collarLinMap (3*e) ∘ mer39Scale (2/3))
          (euc2ProdToEuc4 (p.2.1.1.1,p.2.1.2.1)))
      let u := p.2.1.1.1
      have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.2
      change extBasisModel4D true ((collarLinMap (3*d) ∘ mer39Scale (2/3))
        (euc2ProdToEuc4 (R • u,p.2.1.2.1))) =
        extBasisModel4D true ((collarLinMap (3*e) ∘ mer39Scale (2/3))
          (euc2ProdToEuc4 (u,p.2.1.2.1)))
      rw [mer39PreApply d R hR _ _ hu,← one_smul ℝ u,
        mer39PreApply e 1 zero_lt_one _ _ hu,one_smul]
      have hEq : 1+d*(2*R-3) = 1+e*(2*1-3) := by dsimp [R,e]; ring
      rw [hEq]
    _ = cdxUltra25_wideExitRawFramed e (1,p.2) := cdxUltra25_meridianExitAnnulus_inner he0 he1 p.2
    _ = cdxUltra25_wideExitRawFramed d p := by
      unfold cdxUltra25_wideExitRawFramed
      change torusThickMap _ _ ((1+1*e) • _) = torusThickMap _ _ ((1+(p.1 : ℝ)*d) • _)
      rw [show 1+1*e = 1+(p.1 : ℝ)*d by dsimp [e]; ring]

theorem cdx25B_exit_image_mono {d e : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1/16) (he : 0 < e) (hed : e ≤ d) :
    cdxUltra25_meridianExitAnnulusModel e '' cdx25B_annulus ⊆
        cdxUltra25_meridianExitAnnulusModel d '' cdx25B_annulus ∧
    cdxUltra25_meridianExitAnnulusModel e '' cdx25B_openAnnulus ⊆
        cdxUltra25_meridianExitAnnulusModel d '' cdx25B_openAnnulus := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨p,_,hp⟩ := cdx25B_exit_annulus_param he (hed.trans hd') z hz
    obtain ⟨q,_,hq⟩ := cdxUltra25_direct_exit_rescale hd he hed p
    obtain ⟨hZ,_,hEq⟩ := cdx25B_exit_annulus_of_param hd hd' q
    exact ⟨_,hZ,hEq.trans (hq.symm.trans hp.symm)⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨p,hp,hpEq⟩ := cdx25B_exit_annulus_param he (hed.trans hd') z ⟨hz.1,hz.2.1.le,hz.2.2⟩
    obtain ⟨q,hq,hqEq⟩ := cdxUltra25_direct_exit_rescale hd he hed p
    obtain ⟨_,hZ,hEq⟩ := cdx25B_exit_annulus_of_param hd hd' q
    have ht : 0 < (p.1 : ℝ) := by rw [hp]; linarith [hz.2.1]
    exact ⟨_,hZ (hq ht),hEq.trans (hqEq.symm.trans hpEq.symm)⟩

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




theorem cdx25B_wide_exit_clear_sphere
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k) :
    let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
    let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/16 ∧
      let L := F ∘ cdxUltra25_meridianExitAnnulusModel d
      Disjoint (L '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (L '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (L '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (L '' cdx25B_annulus) := by
  intro p F
  obtain ⟨d,hd,hd',_,_,_,_,_,_,hOut,hOpen,hExact,hSmall⟩ := cdx25B_wide_regular_exit B x j
  let Z := Set.range Sph.D_sph.disc.framing
  have hZ : IsClosed Z := (isCompact_range Sph.D_sph.disc.framing.continuous).isClosed
  have hSeam (q : attachingRegion) : F (torusBasisBMap q) = ((B.branch x).bB j).map q := by
    rw [(B.branch x).hbB_eq j q]
    exact ((GN.glued p).hbasisB_eq (B.branch x).hρx0
      (((B.branch x).hρx_le j).trans (GN.hρcap_le_max p)) q).symm
  have hSeamSub : Set.range (F ∘ torusBasisBMap) ⊆ cdxUltra25_directChildCarrierObs B x := by
    rintro _ ⟨q,rfl⟩
    change F (torusBasisBMap q) ∈ _
    rw [hSeam]
    exact cdx25B_wide_seam_in_body B x j ⟨q,rfl⟩
  have hClear : Disjoint (Set.range (F ∘ torusBasisBMap)) Z :=
    (cdx25B_wide_sphere_clear_carriers B x Sph.toS31CSub25PuncturedDualSphere).symm.mono_left hSeamSub
  obtain ⟨e,he,he',hAvoid⟩ := cdxUltra25_wide_framed_exit_shrink_closed F
    (W.regular p (GN.glued p).sgnV1).1.continuousOn Z hZ hClear
  let a := min d e
  have ha : 0 < a := lt_min hd he
  have ha' : a ≤ 1/16 := (min_le_left _ _).trans hd'
  obtain ⟨hMono,hMonoOpen⟩ := cdx25B_exit_image_mono hd hd' ha (min_le_left _ _)
  have hSub : (F ∘ cdxUltra25_meridianExitAnnulusModel a) '' cdx25B_annulus ⊆
      (F ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,heq⟩ := hMono ⟨z,hz,rfl⟩
    exact ⟨w,hw,congrArg F heq⟩
  have hSubOpen : (F ∘ cdxUltra25_meridianExitAnnulusModel a) '' cdx25B_openAnnulus ⊆
      (F ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_openAnnulus := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,heq⟩ := hMonoOpen ⟨z,hz,rfl⟩
    exact ⟨w,hw,congrArg F heq⟩
  refine ⟨a,ha,ha',hOpen.mono_left hSubOpen,hExact.mono_left hSub,?_,hSmall.mono hSub⟩
  rw [Set.disjoint_left]
  rintro _ ⟨z,hz,rfl⟩ h
  obtain ⟨u,_,hu⟩ := cdx25B_exit_annulus_param ha ha' z hz
  obtain ⟨v,_,hv⟩ := cdxUltra25_direct_exit_rescale he ha (min_le_right _ _) u
  apply hAvoid v
  change F (cdxUltra25_meridianExitAnnulusModel a z) ∈ Z at h
  rwa [← hv,← hu]

end Pointwise
#print axioms cdx25B_exit_annulus_of_param
#print axioms cdx25B_exit_image_mono
#print axioms cdx25B_wide_exit_clear_sphere
end Poincare4DModern.Core
