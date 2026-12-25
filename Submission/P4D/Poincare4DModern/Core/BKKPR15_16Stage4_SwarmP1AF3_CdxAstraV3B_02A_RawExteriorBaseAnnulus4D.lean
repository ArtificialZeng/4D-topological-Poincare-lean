import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_20_StrictBaseCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3A_Stage1SeamAndPathCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_21_BaseAnnulusCoordinates4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Regular annuli over a compact strip in the unstraightened retained base.
All Stage-1 bodies are avoided, including the receiving label. The exterior
radius can be prescribed below any positive bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private r2b_stage1_Aret_helpers r2b_puncture_gap_lt from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3A_Stage1SeamAndPathCaps4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

private theorem strict_fibre_misses_torus (k : Qv.Q.S.κ) {u v : Euc2}
    (hu : ‖u‖ < 1) (hv : ‖v‖ ≤ 1)
    (hstrict : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u-(S1.C k).u j‖)
    (j : Fin (S1.C k).g) :
    (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v)) ∉
      (S1.t k).torusMap j '' modelPuncturedTorus4D := by
  let p : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr hu.le⟩,⟨v,mem_closedBall_zero_iff.mpr hv⟩)
  let F := (S1.B.base k).F (S1.ρ k)
  have hret : F (handleToEuc4 p) ∈ F '' (handleToEuc4 '' {q : StandardHandle |
      ∀ i, (S1.δ k).1 i ≤ ‖(q.1:Euc2)-(S1.C k).u i‖}) :=
    ⟨_,⟨p,fun i => (hstrict i).le,rfl⟩,rfl⟩
  intro hm
  have hs := (S1.t k).hbase_inter_torus j
  have hboth := Set.mem_inter hret hm
  rw [hs] at hboth
  obtain ⟨_,⟨q,hq,rfl⟩,he⟩ := hboth
  have hqret (i : Fin (S1.C k).g) : (S1.δ k).1 i ≤ ‖(q.1:Euc2)-(S1.C k).u i‖ := by
    by_cases hij : i = j
    · subst i; exact hq.ge
    · exact (r2b_puncture_gap_lt ((S1.C k).size_gap (S1.δ k) hij) hq).le
  have heq := ((S1.B.base k).chartOK (S1.ρ k)).2.2.2.2.1
    ⟨q,hqret,rfl⟩ ⟨p,fun i => (hstrict i).le,rfl⟩ he
  have hqeq : q = p := isEmbedding_handleToEuc4.injective heq
  subst q
  exact (ne_of_gt (hstrict j)) hq

private theorem raw_exterior_room (k : Qv.Q.S.κ) {A : Set Euc2} (hA : IsCompact A)
    (hStrict : ∀ u ∈ A, ‖u‖ < 1 ∧ ∀ j : Fin (S1.C k).g,
      (S1.δ k).1 j < ‖u-(S1.C k).u j‖)
    {Z : Set M} (hZ : IsClosed Z) (hClear : Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z)
    (b : ℝ) (hb : 0 < b) :
    let F := (S1.B.base k).F (S1.ρ k)
    ∃ (ε : ℝ) (V : Set Euc4), 0 < ε ∧ ε ≤ b ∧ IsOpen V ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F V ∧
      (∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
      InjOn F V ∧ ∀ u ∈ A, ∀ v : Euc2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε →
        euc2ProdToEuc4 (u,v) ∈ V ∧ F (euc2ProdToEuc4 (u,v)) ∉
          Z ∪ (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) := by
  intro F
  let Aret := {u : Euc2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g,
    (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖}
  let Ret := euc2ProdToEuc4 '' (Aret ×ˢ ClosedD2)
  let D := euc2ProdToEuc4 '' (A ×ˢ ClosedD2)
  obtain ⟨hAc,hEq,hRet⟩ := r2b_stage1_Aret_helpers Qv hLift S1 k
  change F '' Ret = _ at hRet
  change Ret = _ at hEq
  have hDc : IsCompact D := (hA.prod (isCompact_closedBall (0:Euc2) 1)).image euc2ProdToEuc4CLM.continuous
  have hRetc : IsCompact Ret := (hAc.prod (isCompact_closedBall (0:Euc2) 1)).image euc2ProdToEuc4CLM.continuous
  have hDR : D ⊆ Ret := image_mono fun p hp =>
    ⟨⟨(hStrict _ hp.1).1.le,fun j => ((hStrict _ hp.1).2 j).le⟩,hp.2⟩
  obtain ⟨hUF,hcd,hbij,hsub,hinj,_⟩ := (S1.B.base k).chartOK (S1.ρ k)
  obtain ⟨R,hR,hRU,hRI⟩ := r2b_injOn_open_nhds_of_compact hUF hRetc (hEq ▸ hsub) hcd hbij (hEq ▸ hinj)
  let V := Metric.thickening R Ret
  let T := (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (S1.T l.1).stage.toThickened.thickening) ∪
    ⋃ j : Fin (S1.C k).g, (S1.t k).torusMap j '' modelPuncturedTorus4D
  have hT : IsClosed T :=
    (((extra05E_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
      (fun l => (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed)).union
    (isClosed_iUnion_of_finite fun j =>
      (v0_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t k).htor_cd j).continuousOn.mono ((S1.t k).htor_dom j))).isClosed)

  have hDZ : Disjoint (F '' D) (Z ∪ T) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,hp,rfl⟩ hm
    have hret : F w ∈ S1.B.swarmRetainedBase S1.ρ k := by
      rw [← hRet]
      exact ⟨w,hDR hp,rfl⟩
    rcases hm with hz | hfor | htor
    · exact disjoint_left.mp hClear hret hz
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hfor
      apply disjoint_left.mp (S1.stage1_pw l.2) hl
      change F w ∈ (S1.T k).stage.toThickened.thickening
      rw [S1.stage1_thickening_eq]
      exact Or.inl hret
    · obtain ⟨j,hj⟩ := mem_iUnion.mp htor
      rcases hp with ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      exact strict_fibre_misses_torus k (hStrict _ hu).1 (mem_closedBall_zero_iff.mp hv) (hStrict _ hu).2 j hj
  have hVcd := hcd.mono hRU
  have hRoom : IsOpen (V ∩ F ⁻¹' (Z ∪ T)ᶜ) :=
    hVcd.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening (hZ.union hT).isOpen_compl
  obtain ⟨ρ,hρ,hρsub⟩ := hDc.exists_thickening_subset_open hRoom (fun p hp =>
    ⟨Metric.self_subset_thickening hR Ret (hDR hp),fun h => disjoint_left.mp hDZ ⟨p,hp,rfl⟩ h⟩)
  let ε := min (ρ/2) b
  refine ⟨ε,V,lt_min (half_pos hρ) hb,min_le_right _ _,Metric.isOpen_thickening,
    hVcd,fun z hz => hbij _ (hRU hz),hRI,fun u hu v hv hvle => ?_⟩
  let w : Euc 2 := ‖v‖⁻¹ • v
  have hv_pos : 0 < ‖v‖ := by linarith
  have hwn : ‖w‖ = 1 := by
    dsimp only [w]; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),inv_mul_cancel₀ hv_pos.ne']
  have hdiff : ‖v-w‖ = ‖v‖-1 := by
    have he : v-w = (1-‖v‖⁻¹) • v := by dsimp only [w]; rw [sub_smul,one_smul]
    rw [he,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv.le)),
      sub_mul,one_mul,inv_mul_cancel₀ hv_pos.ne']
  have hdist : dist (euc2ProdToEuc4 (u,v)) (euc2ProdToEuc4 (u,w)) = ‖v-w‖ := by
    rw [dist_eq_norm]
    have hEq : euc2ProdToEuc4 (u,v)-euc2ProdToEuc4 (u,w) = euc2ProdToEuc4 (0,v-w) := by
      change euc2ProdToEuc4CLM (u,v) - euc2ProdToEuc4CLM (u,w) = euc2ProdToEuc4CLM (0,v-w)
      rw [← map_sub]; congr 1; exact Prod.ext (sub_self u) rfl
    rw [hEq]
    have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2),v-w)‖^2 = ‖v-w‖^2 := by
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_four,Fin.sum_univ_two]
      simp [euc2ProdToEuc4]
    nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2),v-w)),norm_nonneg (v-w)]
  have hth : euc2ProdToEuc4 (u,v) ∈ Metric.thickening ρ D := by
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u,w),
      ⟨(u,w),⟨hu,mem_closedBall_zero_iff.mpr hwn.le⟩,rfl⟩,?_⟩
    rw [hdist,hdiff]; linarith [min_le_left (ρ/2) b]
  have hzV := hρsub hth

  refine ⟨hzV.1,?_⟩
  rintro (hz | hbdy)
  · exact hzV.2 (Or.inl hz)
  · obtain ⟨l,hl⟩ := mem_iUnion.mp hbdy
    by_cases he : l = k
    · subst l
      rw [S1.stage1_thickening_eq] at hl
      rcases hl with hbase | htor
      · rw [← hRet] at hbase
        obtain ⟨w,hw,heq⟩ := hbase
        have hwe := hRI (Metric.self_subset_thickening hR Ret hw) hzV.1 heq
        rw [hwe] at hw
        rcases hw with ⟨p,hp,he⟩
        have he' := congrArg euc4ToEuc2Prod he
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at he'
        have hsnd : p.2 = v := congrArg Prod.snd he'
        have hv' : v ∈ ClosedD2 := by rw [← hsnd]; exact hp.2
        exact (not_le_of_gt hv) (mem_closedBall_zero_iff.mp hv')
      · exact hzV.2 (Or.inr (Or.inr htor))
    · exact hzV.2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨l,he⟩,hl⟩)))

/-- A regular exterior annulus between two raw retained fibres. The caller
chooses the upper bound on the normal-radius excess. -/
theorem cdxAstraV3B_raw_base_annulus (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k : Qv.Q.S.κ} (budget : ℝ) (hbudget : 0 < budget)
    {a b : Euc 2} (hab : a ≠ b)
    (ha : ‖a‖ < 1/2) (hb : ‖b‖ < 1/2)
    (hac : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖a-(S1.C k).u j‖)
    (hbc : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖b-(S1.C k).u j‖)
    {Z : Set M} (hZ : IsClosed Z)
    (hClear : Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z) :
    let Fstr := (S1.B.base k).F (S1.ρ k)
    ∃ (R : ℝ) (U : Set Euc4) (F : Euc4 → M),
      1 < R ∧ R < 1 + budget ∧
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U ∧
      (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
      Set.InjOn F cdx25B_annulus ∧
      (∀ u : BoundaryS1, F (euc2ProdToEuc4 (u.1,0)) =
        Fstr (euc2ProdToEuc4 (a,R • u.1))) ∧
      (∀ u : BoundaryS1, F (euc2ProdToEuc4 ((3/2 : ℝ) • u.1,0)) =
        Fstr (euc2ProdToEuc4 (b,R • u.1))) ∧
      Disjoint (F '' cdx25B_annulus) (Z ∪ ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) := by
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

  obtain ⟨ε,V,hε,hεle,hV,hFcd,hFbij,hFinj,hExt⟩ := raw_exterior_room k hA hStrict hZ hClear budget hbudget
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
  let U := U₀ ∩ L ⁻¹' V
  have hU : IsOpen U := hLcd.continuousOn.isOpen_inter_preimage hU₀ hV
  have hsub : cdx25B_annulus ⊆ U := by
    intro z hz
    obtain ⟨hzU,ha,hv1,hv2⟩ := hAnn z hz
    refine ⟨hzU,?_⟩
    have hh := (hExt _ ha _ hv1 hv2).1
    change euc2ProdToEuc4 (euc4ToEuc2Prod (L z)) ∈ V at hh
    rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at hh
  let F := Fstr ∘ L
  refine ⟨R,U,F,by dsimp [R]; linarith,by dsimp [R]; linarith,hU,hsub,?_,?_,?_,?_,?_,?_⟩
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
    have hh := (hExt _ ha _ hv1 hv2).2
    change Fstr (L z) ∈ _ at hbad
    change Fstr (euc2ProdToEuc4 (euc4ToEuc2Prod (L z))) ∉ _ at hh
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hh
    exact hh hbad

#print axioms cdxAstraV3B_raw_base_annulus
end Poincare4DModern.Core
