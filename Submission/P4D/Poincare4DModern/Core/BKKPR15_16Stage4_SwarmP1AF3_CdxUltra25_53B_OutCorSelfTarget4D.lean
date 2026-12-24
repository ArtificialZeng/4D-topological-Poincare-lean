import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_52B_OutCorTargetNecessity4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Audit of the target eligibility test: a literal punctured-body target
need not differ from its parent. The outer A collar gives a candidate
point for the self-target of every B branch.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SardAvoid

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {J : Type} [Countable J] {K : Set M}
  {b : J → FramedDiskBoundary M K}

/-- A nonempty open region in a four-manifold contains a point outside
every core of a countable family of smooth immersed two-disks. -/
theorem cdxUltra25_open_region_avoids_countable_cores
    (C : ∀ j : J, SmoothCap4D (b j))
    {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ z ∈ U, ∀ j, z ∉ Set.range (C j).disc.core := by
  obtain ⟨p,hp⟩ := hne
  let e := chartAt Euc4 p
  let W := e '' (U ∩ e.source)
  have hWo : IsOpen W := e.isOpen_image_of_subset_source (hU.inter e.open_source) inter_subset_right
  have hWn : W.Nonempty := ⟨e p,p,⟨hp,mem_chart_source _ _⟩,rfl⟩
  let F (j : J) := discCoreMap4D (C j).disc
  let D (j : J) : Set Euc2 := F j ⁻¹' e.source
  have hFcd (j : J) : ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (F j) :=
    swarmW03_contMDiff_discCoreMap4D _
  have hzero : volume (⋃ j : J, (e ∘ F j) '' D j) = 0 := by
    apply measure_iUnion_null
    intro j
    apply volume_image_eq_zero_of_lt (by omega : 2 < 4)
    have he : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e e.source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,Euc4)) (n := ∞) _)
    have hcd : ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (e ∘ F j) (D j) :=
      he.comp (hFcd j).contMDiffOn (fun _ h => h)
    exact (contMDiffOn_iff_contDiffOn.mp hcd).differentiableOn (by simp)
  have hnot : ¬ W ⊆ ⋃ j : J, (e ∘ F j) '' D j := fun h =>
    hWo.measure_ne_zero volume hWn (measure_mono_null h hzero)
  obtain ⟨v,hv,hbad⟩ := Set.not_subset.mp hnot
  obtain ⟨z,hz,rfl⟩ := hv
  refine ⟨z,hz.1,?_⟩
  intro j hc
  obtain ⟨u,hu⟩ := hc
  apply hbad
  refine mem_iUnion.mpr ⟨j,u.1,?_,?_⟩
  · change discCoreMap4D (C j).disc u.1 ∈ e.source
    rw [discCoreMap4D_eq_core _ u,hu]
    exact hz.2
  · change e (discCoreMap4D (C j).disc u.1) = e z
    rw [discCoreMap4D_eq_core _ u,hu]

end SardAvoid

section Self
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
  (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
  (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

/-- A point on the initial attaching region lies in the same corner
chart as the target label; independent of the generic cap's interior. -/
private theorem cdxUltra25_B_attach_in_target_chart (x : I)
    (hx : x.2.1.isRight = true) :
    ∃ w ∈ Set.range (G.C x).disc.framing, w ∈
      (Qv.Q.cornerChart (r2bChildATargetLabel sep x)).chart.imgBall := by
  let q := extra05E_baseAttPt
  refine ⟨(G.C x).disc.framing q.1,⟨q.1,rfl⟩,?_⟩
  rw [(G.C x).disc.agrees_boundary q]
  rcases x with ⟨k,⟨j|j,hj⟩⟩
  · simp at hx
  · let j' := j.cast (sep.hG_eq k)
    cases hk : S1.kind k j' with
    | localFill =>
      change S1.isParTorus k j' at hj
      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk] at hj
    | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
      have hPar := S1.parTorus_eq_of_kind k j' hk hj
      have hl : r2bChildATargetLabel sep ⟨k,⟨Sum.inr j,hj⟩⟩ = l := hPar.1
      rw [hl]
      change (S1.t k).torusMap j' (torusBasisBMap q) ∈ _
      rw [hB q, ← (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).basisB_eq q]
      exact f3s2_parTorus_subset_cornerImgBall Qv hLift l sgn hα hρ0 hρ
        ⟨torusBasisBMap q, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
          (torusBasis_mem_and_not_bdry.2 q).1,rfl⟩

include hFull

/-- All A outer collar points avoid full B attaching regions and the
arched crescents. The signed second coordinate is strictly positive
on A, whereas crescents have a negative coordinate. -/
private theorem cdxUltra25_A_outer_avoids_fixed_B_obstacles
    (l : Qv.Q.S.κ) (p : StandardHandle) (hp : (1/2 : ℝ) ≤ ‖(p.1 : Euc2)‖) :
    (∀ m, (sep.M_A1 l).disc.framing p ∉
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) ∧
    (∀ m, (sep.M_A1 l).disc.framing p ∉
       (Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent) ∧
    (∀ m, (sep.M_A1 l).disc.framing p ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  rw [sep.hMA1_collar l p hp]
  constructor
  · intro m hc
    obtain ⟨q,hq⟩ := hc
    by_cases h : l = m
    · subst m
      exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l)
        ⟨p,hp,rfl⟩ ⟨q.1,((outCaps.toF3S2.clean.capB l).disc.agrees_boundary q).trans hq⟩
    · exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_foreignCaps l m h)
        ⟨p,hp,rfl⟩ (Or.inr ⟨q.1,((Qv.capSmooth m (extra05_capBIdx Qv m)).disc.agrees_boundary q).trans hq⟩)
  · constructor
    · intro m hc
      obtain ⟨z,hz,he⟩ := hc
      by_cases h : l = m
      · subst m
        rw [outCaps.toF3S2.capA_outer_framing_eq l p hp] at he
        have hε := outCaps.toF3S2.epsA_pos l
        have hε' : outCaps.toF3S2.epsA l ≤ 1/128 := (outCaps.toF3S2.epsA_le l).trans (by norm_num)
        have hzB := (v0ModelArchedCrescent_bounds hz).2.2.2.2.2.1
        have hpB := spOutA_ext_mem_ball2 hε hε' (spOutA_qThin p)
        have he' := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4) hzB))
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4) hpB)) he
        have hpos := (spOutA_ext_snd_pos hε hε' (spOutA_qThin p)).1
        have hneg := (v0ModelArchedCrescent_bounds hz).2.2.2.2.1
        rw [he'] at hneg
        linarith
      · have hzB := (v0ModelArchedCrescent_bounds hz).2.2.2.2.2.1
        have hm : (Qv.Q.cornerChart m).chart.scaledEmbed z ∈ (Qv.Q.cornerChart m).chart.imgBall :=
          (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
            ⟨z,Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4) hzB),rfl⟩
        exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint h)
          (outCaps.toF3S2.capA_outer_mem_imgBall l p hp) (he ▸ hm)

    · intro m hc
      have hmodel : (outCaps.toF3S2.clean.capA l).disc.framing p ∈
          (Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelNeckAndSlab := by
        rcases hc with ⟨u,hu,he⟩ | ⟨z,hz,he⟩
        · exact ⟨_,Or.inl ⟨u,hu,rfl⟩,he⟩
        · exact ⟨z,Or.inr hz,he⟩
      obtain ⟨z,hz,he⟩ := hmodel
      have hzB := v0ModelNeckAndSlab_subset_ball2 hz
      by_cases h : l = m
      · subst m
        rw [outCaps.toF3S2.capA_outer_framing_eq l p hp] at he
        let q := spOutA_qThin p
        have hε := outCaps.toF3S2.epsA_pos l
        have hε' : outCaps.toF3S2.epsA l ≤ 1/128 := (outCaps.toF3S2.epsA_le l).trans (by norm_num)
        have hpB := spOutA_ext_mem_ball2 hε hε' q
        have he' := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4) hzB))
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4) hpB)) he
        have hβ : |(q.2 : Euc2) 1 / 8| ≤ (1/8 : ℝ) := by
          rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 8)]
          have hb := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.2.1 (1:Fin 2)).trans (mem_closedBall_zero_iff.mp q.2.2)
          linarith
        have hR2 := (spOutA_R1_R2_pos hε hε' (norm_nonneg (q.1 : Euc2))
          (mem_closedBall_zero_iff.mp q.1.2) hβ).2.1
        have hgt : 1 < ‖euc4SndCLM (spOutA_ext (outCaps.toF3S2.epsA l) (handleToEuc4 q))‖ := by
          rw [(spOutA_ext_norms hε hε' q).2]
          exact hR2
        have hle : ‖euc4SndCLM z‖ ≤ 1 := by
          rcases hz with ⟨u,hu,rfl⟩ | ⟨q',hq',rfl⟩
          · have h := v0ModelExactNeck_fst_snd hu
            rw [h.2.2.1]
            exact h.2.2.2.2.1
          · rw [v0ModelMeridianB_w1Zero_snd_norm q' hq'.2]
            nlinarith [mem_closedBall_zero_iff.mp q'.1.2]
        rw [he'] at hle
        exact (not_le_of_gt hgt) hle
      · have hm : (Qv.Q.cornerChart m).chart.scaledEmbed z ∈ (Qv.Q.cornerChart m).chart.imgBall :=
          (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
            ⟨z,Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4) hzB),rfl⟩
        exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint h)
          (outCaps.toF3S2.capA_outer_mem_imgBall l p hp) (he ▸ hm)

/-- All B-sides have a literal eligible self-target. Consequently, the
targetless-crossing test cannot establish a global Case-B obstruction. -/
theorem cdxUltra25_B_self_target_eligible
    (x : I) (hx : x.2.1.isRight = true) :
    CdxUltra25OutCorTargetEligible sep G x x := by
  let l := r2bChildATargetLabel sep x
  let a : ℝ := 3/4
  let C := sep.M_A1 l
  let R : Set Euc4 :=
    {z | a < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 1 ∧ ‖euc4SndCLM z‖ < 1}
  have hRo : IsOpen R :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hHandle : ∀ z ∈ R, ∃ p : StandardHandle, handleToEuc4 p = z ∧ a < ‖(p.1 : Euc2)‖ := by
    intro z hz
    let p : StandardHandle := (⟨euc4FstCLM z,mem_closedBall_zero_iff.mpr hz.2.1.le⟩,
      ⟨euc4SndCLM z,mem_closedBall_zero_iff.mpr hz.2.2.le⟩)
    exact ⟨p,euc2ProdToEuc4_euc4ToEuc2Prod z,hz.1⟩
  let V : Set M := C.disc.extMap '' R
  have hVo : IsOpen V :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hRo C.disc.contMDiff_extMap.contMDiffOn
      (fun z hz => by obtain ⟨p,hp,_⟩ := hHandle z hz; rw [← hp]; exact C.bij_fderiv p)
      hRo Subset.rfl
  let U : Set M := (V ∩ (S1.T x.1).stage.toThickened.thickeningᶜ) ∩
    (SwarmV5Close.v5cStage1ExtObstacle S1 x.1)ᶜ
  have hUo : IsOpen U := (hVo.inter (S1.T x.1).stage.toThickened.isCompact_thickening.isClosed.isOpen_compl).inter
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1).isOpen_compl
  let s : ℝ := (a+1)/2
  have ha0 : 0 ≤ a := by norm_num [a]
  have ha1 : a < 1 := by norm_num [a]
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have has : a < s := by dsimp [s]; linarith
  let u : ClosedD2 := ⟨s • torusBaseE0, mem_closedBall_zero_iff.mpr (by rw [norm_smul,Real.norm_of_nonneg hs0,norm_torusBaseE0,mul_one]; exact hs1.le)⟩
  let p : StandardHandle := (u,⟨0,mem_closedBall_self zero_le_one⟩)
  have hu : ‖(u : Euc2)‖ = s := by change ‖s • torusBaseE0‖ = s; rw [norm_smul,Real.norm_of_nonneg hs0,norm_torusBaseE0,mul_one]
  let z₀ := C.disc.core u
  have hV : z₀ ∈ V := by
    refine ⟨handleToEuc4 p,?_,C.disc.extMap_eq p⟩
    change a < ‖euc4FstCLM (handleToEuc4 p)‖ ∧ ‖euc4FstCLM (handleToEuc4 p)‖ < 1 ∧ ‖euc4SndCLM (handleToEuc4 p)‖ < 1
    simp only [handleToEuc4,euc4FstCLM,euc4SndCLM,ContinuousLinearMap.coe_mk',LinearMap.coe_mk,AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4,p,hu,norm_zero]
    exact ⟨has,hs1,by norm_num⟩
  have hStage (k : Qv.Q.S.κ) : z₀ ∉ (S1.T k).stage.toThickened.thickening := by
    intro hz
    rw [S1.stage1_thickening_eq k] at hz
    rcases hz with hb | ht
    · exact Set.disjoint_left.mp (sep.hM1_clear_retBase l k) hb (Or.inl ⟨u,rfl⟩)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp ht
      exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor l k j) hj (Or.inl ⟨u,rfl⟩)
  have hExt : z₀ ∉ SwarmV5Close.v5cStage1ExtObstacle S1 x.1 := by
    intro hz
    rcases hz with (hforeign | hfill) | (hown | hcol)
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hforeign
      exact hStage k.1 hk
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hfill
      obtain ⟨j,hj⟩ := mem_iUnion.mp hk
      cases hKind : S1.kind k j with
      | localFill =>
        rw [hKind] at hj
        have hn : ¬ S1.isParTorus k j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hKind]
        exact Set.disjoint_left.mp (sep.hM1_clear_localFill_closed l k j hn) hj (Or.inl ⟨u,rfl⟩)
      | parallelTorus =>
        rw [hKind] at hj
        exact hj
    · exact Set.disjoint_left.mp (sep.hMA1_outerCollar l x.1) ⟨u,rfl⟩ (Set.image_subset_range _ _ hown)
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hcol
      exact Set.disjoint_left.mp (sep.hMA1_outerCollar l k.1) ⟨u,rfl⟩ hk
  have hUn : U.Nonempty := ⟨z₀,⟨hV,hStage x.1⟩,hExt⟩
  let _ : Countable Qv.Q.S.κ := countable_of_locallyFinite_nonempty Qv.Q.S.whitney_lf
    (fun k => ⟨(Qv.Q.S.whitney k).core ⟨0,mem_closedBall_self zero_le_one⟩,
      (Qv.Q.S.whitney k).range_core_subset ⟨⟨0,mem_closedBall_self zero_le_one⟩,rfl⟩⟩)
  let D (k : Qv.Q.S.κ × Bool) := r2bChildAMOppCap sep k.1 k.2
  obtain ⟨z,hz,hMD⟩ := cdxUltra25_open_region_avoids_countable_cores D hUo hUn
  have hMA (m : Qv.Q.S.κ) : z ∉ Set.range (sep.M_A1 m).disc.core := hMD (m,true)
  obtain ⟨v,hv,hvz⟩ := hz.1.1
  obtain ⟨q,hq,hqa⟩ := hHandle v hv
  have hzq : C.disc.framing q = z := (C.disc.extMap_eq q).symm.trans (hq ▸ hvz)
  have hqhalf : (1/2 : ℝ) ≤ ‖(q.1 : Euc2)‖ := by dsimp only [a] at hqa; linarith
  have hA := cdxUltra25_A_outer_avoids_fixed_B_obstacles sep hFull l q hqhalf
  have hCorner : z ∈ (Qv.Q.cornerChart l).chart.imgBall := by
    rw [← hzq,sep.hMA1_collar l q hqhalf]
    exact outCaps.toF3S2.capA_outer_mem_imgBall l q hqhalf
  obtain ⟨w,hw,hWcorner⟩ := cdxUltra25_B_attach_in_target_chart sep G x hx
  have hsmall := hasControlDiameter_mono_radius (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill))
    (Qv.Q.cornerChart l).imgBall_small
  refine ⟨⟨w,hw,hw⟩, z, ?_,hz.1.2,hz.2,?_,?_,hMA,?_,w,hw, hsmall w hWcorner z hCorner,hsmall z hCorner w hWcorner⟩
  · rw [r2bChildAMOppCap_range_eq,hx]
    exact ⟨q,hzq⟩
  · intro m
    rw [← hzq]
    exact hA.1 m
  · intro m hm
    rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hm
    rcases hm with hNS | hMB
    · exact hA.2.2 m (hzq.symm ▸ hNS)
    · exact (hMD (m,false)) (Set.image_subset_range _ _ hMB)
  · intro m
    rw [← hzq]
    exact hA.2.1 m

end Self

#print axioms cdxUltra25_open_region_avoids_countable_cores
#print axioms cdxUltra25_B_self_target_eligible
end Poincare4DModern.Core
