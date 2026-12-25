import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_20_StrictBaseCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3A_Stage1SeamAndPathCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_21_BaseAnnulusCoordinates4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Lift the full-dimensional regular annular base segment into the
straightened Stage-1 chart with actual obstacle clearance. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private r2b_stage1_Aret_helpers from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3A_Stage1SeamAndPathCaps4D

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





set_option maxHeartbeats 1400000 in
/-- An embedded smooth thickened annulus runs between the normal circles
over any two distinct strictly retained points in the inner base half.
The entire annulus avoids all Stage-1 thickenings, the punctured sphere
interior, and any closed obstacle already clear of the retained base. -/
theorem cdx25B_lifted_base_annulus
    {Z_body : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k)
    {a b : Euc 2} (hab : a ≠ b)
    (ha : ‖a‖ < 1/2) (hb : ‖b‖ < 1/2)
    (hac : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖a-(S1.C k).u j‖)
    (hbc : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖b-(S1.C k).u j‖)
    {Z : Set M} (hZ : IsClosed Z)
    (hClear : Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z) :
    let Fstr := (S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv
    ∃ (R : ℝ) (U : Set Euc4) (F : Euc4 → M),
      1 < R ∧ R < 1 + Sph.ε_punc ∧
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U ∧
      (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
      Set.InjOn F cdx25B_annulus ∧
      (∀ u : BoundaryS1, F (euc2ProdToEuc4 (u.1,0)) =
        Fstr (euc2ProdToEuc4 (a,R • u.1))) ∧
      (∀ u : BoundaryS1, F (euc2ProdToEuc4 ((3/2 : ℝ) • u.1,0)) =
        Fstr (euc2ProdToEuc4 (b,R • u.1))) ∧
      Disjoint (F '' cdx25B_annulus) (Z ∪ ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∧
      Disjoint (F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) := by
  intro Fstr
  obtain ⟨Ψ,y,d,hd,ha',hb',hstrip⟩ :=
    cdx25B_exists_smooth_retainedStrip (by norm_num : 0 < (1/2 : ℝ))
      ((S1.C k).size_pos (S1.δ k)) ((S1.C k).size_half (S1.δ k))
      ((S1.C k).size_gap (S1.δ k)) hab ha hb hac hbc
  let B : Set (Euc 2) := {p | |p 0| ≤ 1/4+d ∧ |p 1-y| ≤ d}
  let A : Set (Euc 2) := Ψ.toEquiv '' B
  have hBcl : IsClosed B :=
    (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs) continuous_const).inter
      (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).sub continuous_const).abs continuous_const)
  have hB : IsCompact B := by
    refine (isCompact_closedBall (0 : Euc 2) (1/4+2*d+|y|)).of_isClosed_subset hBcl ?_
    intro p hp
    rw [mem_closedBall_zero_iff]
    have hp0 : |p 0| ≤ 1/4+d := hp.1
    have hp1 : |p 1| ≤ d+|y| := by
      have h := abs_add_le (p 1-y) y
      rw [sub_add_cancel] at h
      linarith [hp.2]
    have hs : ‖p‖^2 = (p 0)^2+(p 1)^2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]; simp [Real.norm_eq_abs,sq_abs]
    have h1 : ‖p‖ ≤ |p 0|+|p 1| := by
      nlinarith [norm_nonneg p,abs_nonneg (p 0),abs_nonneg (p 1),sq_abs (p 0),sq_abs (p 1),
        mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]
    linarith
  have hA : IsCompact A := hB.image Ψ.contDiff_toFun.continuous
  have hStrict (u : Euc 2) (hu : u ∈ A) :
      ‖u‖ < 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u-(S1.C k).u j‖ := by
    rcases hu with ⟨p,hp,rfl⟩
    obtain ⟨hp1,hpc⟩ := hstrip p hp.1 hp.2
    exact ⟨hp1.trans (by norm_num),hpc⟩
  have hRet : Fstr '' (euc2ProdToEuc4 '' (A ×ˢ ClosedD2)) ⊆ S1.B.swarmRetainedBase S1.ρ k := by
    obtain ⟨_,_,hRet_eq⟩ := r2b_stage1_Aret_helpers Qv hLift S1 k
    have he : Fstr '' (euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧
        ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖} ×ˢ ClosedD2)) =
        S1.B.swarmRetainedBase S1.ρ k := by
      change (((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv) '' _) = _
      rw [Set.image_comp,cdx25B_straightening_image_retained Sph]
      exact hRet_eq
    rw [← he]
    exact Set.image_mono (Set.image_mono (fun p hp =>
      ⟨⟨(hStrict p.1 hp.1).1.le,fun j => ((hStrict p.1 hp.1).2 j).le⟩,hp.2⟩))
  obtain ⟨ε,hε,hεle,hExt⟩ := cdx25B_strict_patch_exterior Sph hA hStrict hZ
    (hClear.mono_left hRet)
  let R := 1+ε/2
  let e := ε/4
  let L := cdx25B_baseAnnulusCoord Ψ y d R e
  let U₀ := cdx25B_baseAnnulusDom R e
  have hU₀ := cdx25B_baseAnnulusDom_open R e
  have hLcd := cdx25B_baseAnnulus_contDiffOn Ψ y d R e
  obtain ⟨hLinj,hLbij⟩ := cdx25B_baseAnnulus_regular Ψ y hd.ne' (show e ≠ 0 by dsimp [e]; positivity)
  have hAnn (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      z ∈ U₀ ∧ (euc4FstCLM (L z)) ∈ A ∧
      1 < ‖euc4SndCLM (L z)‖ ∧ ‖euc4SndCLM (L z)‖ ≤ 1+ε := by
    have hu : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hu' : ‖euc4FstCLM z‖ ≤ 3/2 := hz.2.1
    have hw (i : Fin 2) : |(euc4SndCLM z) i| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) i).trans hz.2.2
    have hr1 : 1 < R+e*(euc4SndCLM z) 1 := by
      dsimp [R,e]; nlinarith [(abs_le.mp (hw 1)).1, mul_nonneg hε.le (show 0 ≤ (euc4SndCLM z) 1+1 by linarith [(abs_le.mp (hw 1)).1])]
    have hr2 : R+e*(euc4SndCLM z) 1 ≤ 1+ε := by
      dsimp [R,e]; nlinarith [(abs_le.mp (hw 1)).2, mul_nonneg hε.le (show 0 ≤ 1-(euc4SndCLM z) 1 by linarith [(abs_le.mp (hw 1)).2])]
    have hzU : z ∈ U₀ := ⟨norm_ne_zero_iff.mp (by linarith),by linarith⟩
    refine ⟨hzU,?_,?_,?_⟩
    · let p : Euc 2 := WithLp.toLp 2 ![‖euc4FstCLM z‖-5/4, y+d*(euc4SndCLM z) 0]
      have hp : p ∈ B := by
        change |‖euc4FstCLM z‖-5/4| ≤ 1/4+d ∧ |y+d*(euc4SndCLM z) 0-y| ≤ d
        constructor
        · exact abs_le.mpr ⟨by linarith,by linarith⟩
        · rw [add_sub_cancel_left,abs_mul,abs_of_pos hd]
          exact mul_le_of_le_one_right hd.le (hw 0)
      refine ⟨p,hp,?_⟩
      change Ψ.toEquiv p = euc4FstCLM (euc2ProdToEuc4 (Ψ.toEquiv p,_))
      change Ψ.toEquiv p = (euc4ToEuc2Prod (euc2ProdToEuc4 (Ψ.toEquiv p,_))).1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [cdx25B_baseAnnulus_norm Ψ y d R e hzU]; exact hr1
    · rw [cdx25B_baseAnnulus_norm Ψ y d R e hzU]; exact hr2
  obtain ⟨V,hV,hVsub,hFcd,hFbij,hFinj⟩ := Sph.hFstr_open_dom
  let U := U₀ ∩ L ⁻¹' V
  have hU : IsOpen U := hLcd.continuousOn.isOpen_inter_preimage hU₀ hV
  have hsub : cdx25B_annulus ⊆ U := by
    intro z hz
    obtain ⟨hzU,ha,hv1,hv2⟩ := hAnn z hz
    refine ⟨hzU,hVsub ?_⟩
    refine ⟨euc4ToEuc2Prod (L z),⟨⟨(hStrict _ ha).1.le,fun j => ((hStrict _ ha).2 j).le⟩,
      mem_closedBall_zero_iff.mpr ?_⟩,euc2ProdToEuc4_euc4ToEuc2Prod _⟩
    change ‖euc4SndCLM (L z)‖ ≤ 1+2*Sph.ε_punc
    linarith [Sph.hε_pos]
  let F := Fstr ∘ L
  refine ⟨R,U,F,by dsimp [R]; linarith,by dsimp [R]; linarith,hU,hsub,?_,?_,?_,?_,?_,?_,?_⟩
  · exact hFcd.comp (hLcd.mono Set.inter_subset_left).contMDiffOn (fun z hz => hz.2)
  · intro z hz
    let c := chartAt Euc4 (Fstr (L z))
    have hDc : DifferentiableAt ℝ (c ∘ Fstr) (L z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hFcd.contMDiffAt (hV.mem_nhds hz.2)))).differentiableAt (by simp)
    have hDL := (hLcd.contDiffAt (hU₀.mem_nhds hz.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((c ∘ Fstr) ∘ L) z)
    rw [fderiv_comp _ hDc hDL]
    exact (hFbij _ hz.2).comp (hLbij _ hz.1)
  · intro z hz w hw heq
    exact hLinj (hsub hz).1 (hsub hw).1 (hFinj (hsub hz).2 (hsub hw).2 heq)
  · intro u
    have hu := norm_eq_one_of_boundaryS1 u
    change Fstr (L (euc2ProdToEuc4 (u.1,0))) = _
    congr 1
    unfold L cdx25B_baseAnnulusCoord
    change euc2ProdToEuc4 (Ψ.toEquiv (WithLp.toLp 2 ![‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u.1,0))).1‖-5/4,
      y+d*(euc4ToEuc2Prod (euc2ProdToEuc4 (u.1,0))).2 0]),
      ((R+e*(euc4ToEuc2Prod (euc2ProdToEuc4 (u.1,0))).2 1)/‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u.1,0))).1‖) •
        (euc4ToEuc2Prod (euc2ProdToEuc4 (u.1,0))).1) = _
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4,hu,PiLp.zero_apply,mul_zero,add_zero,div_one]
    rw [show (1 : ℝ)-5/4 = -(1/4) by norm_num,ha']
  · intro u
    have hu := norm_eq_one_of_boundaryS1 u
    change Fstr (L (euc2ProdToEuc4 ((3/2 : ℝ) • u.1,0))) = _
    congr 1
    have hpos : ‖(3/2 : ℝ) • u.1‖ = 3/2 := by rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2),hu,mul_one]
    unfold L cdx25B_baseAnnulusCoord
    have hfst : euc4FstCLM (euc2ProdToEuc4 ((3/2 : ℝ) • u.1,0)) = (3/2 : ℝ) • u.1 := by
      ext i; fin_cases i <;> rfl
    have hsnd : euc4SndCLM (euc2ProdToEuc4 ((3/2 : ℝ) • u.1,0)) = 0 := by
      ext i; fin_cases i <;> rfl
    simp only [hfst,hsnd,hpos,PiLp.zero_apply,mul_zero,add_zero]
    rw [show (3/2 : ℝ)-5/4 = 1/4 by norm_num,hb',smul_smul]
    rw [show R/(3/2)*(3/2) = R by ring]
  · rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hbad
    obtain ⟨_,ha,hv1,hv2⟩ := hAnn z hz
    have hh := hExt _ ha _ hv1 hv2
    change Fstr (L z) ∈ _ at hbad
    change Fstr (euc2ProdToEuc4 (euc4ToEuc2Prod (L z))) ∉ _ at hh
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hh
    exact hh hbad
  · rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hhit
    obtain ⟨_,ha,hv1,hv2⟩ := hAnn z hz
    have hmem : F z ∈ Fstr ''
        (euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖} ×ˢ
        {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1+Sph.ε_punc})) := by
      exact ⟨L z,⟨euc4ToEuc2Prod (L z),⟨⟨(hStrict _ ha).1.le,fun j => ((hStrict _ ha).2 j).le⟩,
        hv1,hv2.trans (by linarith)⟩,euc2ProdToEuc4_euc4ToEuc2Prod _⟩,rfl⟩
    exact Set.disjoint_left.mp Sph.hOpen_disj_innerShell hhit hmem

#print axioms cdx25B_lifted_base_annulus
end Poincare4DModern.Core
