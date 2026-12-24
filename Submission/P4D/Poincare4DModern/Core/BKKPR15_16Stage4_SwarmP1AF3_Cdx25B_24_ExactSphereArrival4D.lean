import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_23_ArrivalCoordinates4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_20_StrictBaseCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3A_Stage1SeamAndPathCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_21_BaseAnnulusCoordinates4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact 4D framed arrival at the dual sphere, using the V2
vertical-cylinder clearance rather than an assumed annulus. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}





set_option maxHeartbeats 1200000 in
/-- For every smaller exterior radius, construct a fully regular embedded
annulus arriving at the punctured sphere with its exact full attaching map.
All obstacle clearances and the corner-ball bound are inherited from the
vertical-cylinder certificate. The outer boundary is explicitly given as a
normal circle with the full base-normal framing disk. -/
theorem cdx25B_exact_sphere_arrival
    {Z_body : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k)
    {R : ℝ} (hR : 1 < R) (hR' : R < 1+Sph.ε_punc) :
    let Fstr := (S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv
    ∃ (U : Set Euc4) (F : Euc4 → M),
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U ∧
      (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
      Set.InjOn F cdx25B_annulus ∧
      (∀ q : attachingRegion, F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
      (∀ q : attachingRegion, F (euc2ProdToEuc4 ((3/2 : ℝ) • q.1.1.1,q.1.2.1)) =
        Fstr (euc2ProdToEuc4 (Sph.x_hit.1+Sph.ρ_punc • q.1.2.1,R • q.1.1.1))) ∧
      F '' cdx25B_annulus ⊆ (Qv.Q.cornerChart k).chart.imgBall ∧
      Disjoint (F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_body ∪
          (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
          (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) ∪
          s2bLocalFillGropeUnion S1 ∪
          (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
      Disjoint (F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) := by
  intro Fstr
  let C := 1+Sph.ε_punc
  let L := 2*(R-C)
  let A := cdx25B_arrivalCoord Sph.x_hit.1 Sph.ρ_punc C L
  let U₀ := cdx25B_arrivalDom C L
  let Cyl := euc2ProdToEuc4 '' (Metric.closedBall Sph.x_hit.1 Sph.ρ_punc ×ˢ
    {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1+Sph.ε_punc})
  have hL : L < 0 := by dsimp [L,C]; linarith
  have hAcd := cdx25B_arrival_contDiffOn Sph.x_hit.1 Sph.ρ_punc C L
  have hU₀ := cdx25B_arrivalDom_open C L
  obtain ⟨hAinj,hAbij⟩ := cdx25B_arrival_regular Sph.x_hit.1 Sph.hρ_pos.ne' hL.ne
  have hAnn : ∀ z ∈ cdx25B_annulus, z ∈ U₀ ∧ A z ∈ Cyl := by
    intro z hz
    have hu : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hu' : ‖euc4FstCLM z‖ ≤ 3/2 := hz.2.1
    have hw : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
    have hrad1 : R ≤ C+L*(‖euc4FstCLM z‖-1) := by
      have hh := mul_le_mul_of_nonpos_left
        (show ‖euc4FstCLM z‖-1 ≤ 1/2 by linarith) hL.le
      have he : C+L*(1/2) = R := by dsimp [L]; ring
      linarith
    have hrad2 : C+L*(‖euc4FstCLM z‖-1) ≤ C := by
      linarith [mul_nonpos_of_nonpos_of_nonneg hL.le (sub_nonneg.mpr hu)]
    have hzU : z ∈ U₀ := ⟨norm_ne_zero_iff.mp (by linarith),by linarith⟩
    refine ⟨hzU,?_⟩
    refine ⟨euc4ToEuc2Prod (A z),⟨?_,?_,?_⟩,euc2ProdToEuc4_euc4ToEuc2Prod _⟩
    · change (euc4FstCLM (A z)) ∈ Metric.closedBall Sph.x_hit.1 Sph.ρ_punc
      have hf : euc4FstCLM (A z) = Sph.x_hit.1 + Sph.ρ_punc • euc4SndCLM z := by
        unfold A cdx25B_arrivalCoord
        ext i; fin_cases i <;> rfl
      rw [hf,Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg Sph.hρ_pos.le]
      exact mul_le_of_le_one_right Sph.hρ_pos.le hw
    · change 1 < ‖euc4SndCLM (A z)‖
      rw [cdx25B_arrival_norm Sph.x_hit.1 Sph.ρ_punc C L hzU]
      exact hR.trans_le hrad1
    · change ‖euc4SndCLM (A z)‖ ≤ C
      rw [cdx25B_arrival_norm Sph.x_hit.1 Sph.ρ_punc C L hzU]
      exact hrad2
  have hCylRet : Cyl ⊆ euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧
      ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖} ×ˢ
      {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1+Sph.ε_punc}) := by
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    have hbox := Sph.hBox_ret u (Metric.closedBall_subset_closedBall
      (by linarith [Sph.hρ_lt_box,Sph.hρ_pos]) hu)
    exact ⟨(u,v),⟨⟨hbox.1.le,fun j => (hbox.2 j).le⟩,hv⟩,rfl⟩
  obtain ⟨V,hV,hVsub,hFcd,hFbij,hFinj⟩ := Sph.hFstr_open_dom
  have hCylV : Cyl ⊆ V := by
    intro z hz
    rcases hCylRet hz with ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    exact hVsub ⟨(u,v),⟨hu,mem_closedBall_zero_iff.mpr
      (by linarith [hv.2,Sph.hε_pos])⟩,rfl⟩
  let U := U₀ ∩ A ⁻¹' V
  have hU : IsOpen U := hAcd.continuousOn.isOpen_inter_preimage hU₀ hV
  have hsub : cdx25B_annulus ⊆ U := fun z hz => ⟨(hAnn z hz).1,hCylV (hAnn z hz).2⟩
  let F := Fstr ∘ A
  have hImg : F '' cdx25B_annulus ⊆ Fstr '' Cyl := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨A z,(hAnn z hz).2,rfl⟩
  refine ⟨U,F,hU,hsub,?_,?_,?_,?_,?_,hImg.trans Sph.hArr_sub_cball,?_,?_⟩
  · exact hFcd.comp (hAcd.mono Set.inter_subset_left).contMDiffOn (fun z hz => hz.2)
  · intro z hz
    let c := chartAt Euc4 (Fstr (A z))
    have hd : DifferentiableAt ℝ (c ∘ Fstr) (A z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hFcd.contMDiffAt (hV.mem_nhds hz.2)))).differentiableAt (by simp)
    have ha := (hAcd.contDiffAt (hU₀.mem_nhds hz.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((c ∘ Fstr) ∘ A) z)
    rw [fderiv_comp _ hd ha]
    exact (hFbij _ hz.2).comp (hAbij _ hz.1)
  · intro z hz w hw he
    exact hAinj (hsub hz).1 (hsub hw).1 (hFinj (hsub hz).2 (hsub hw).2 he)
  · intro q
    change Fstr (A (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))) = Sph.b_punc.map q
    have he := cdx25B_arrival_boundary Sph.x_hit.1 Sph.ρ_punc C L (by norm_num : (0:ℝ)<1) q
    simp only [one_smul,sub_self,mul_zero,add_zero] at he
    unfold A
    rw [he]
    exact (Sph.hb_punc_eq q).symm
  · intro q
    change Fstr (A (euc2ProdToEuc4 ((3/2 : ℝ) • q.1.1.1,q.1.2.1))) = _
    unfold A
    rw [cdx25B_arrival_boundary Sph.x_hit.1 Sph.ρ_punc C L (by norm_num : (0:ℝ)<3/2) q]
    rw [show C+L*((3/2:ℝ)-1) = R by dsimp [L]; ring]
  · exact Sph.hArr_disj_obs.mono_left hImg
  · exact Sph.hOpen_disj_innerShell.symm.mono_left (hImg.trans (Set.image_mono hCylRet))

#print axioms cdx25B_exact_sphere_arrival
end Poincare4DModern.Core
