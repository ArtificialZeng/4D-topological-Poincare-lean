import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_19_SmoothRetainedStrip4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3A_Stage1SeamAndPathCaps4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Uniform exterior room over compact strictly retained base patches. -/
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





/-- The straightening never moves a strict base point to a puncture
seam, regardless of its normal coordinate. -/
lemma cdx25B_straightening_strict
    {Z_body : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k)
    {u v : Euc 2} (hu : ‖u‖ < 1)
    (hclear : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u-(S1.C k).u j‖) :
    let u' := (euc4ToEuc2Prod (Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u,v)))).1
    ‖u'‖ < 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u'-(S1.C k).u j‖ := by
  intro u'
  by_cases h : u ∈ Metric.ball Sph.x_hit.1 Sph.r_str_box
  · have hu' : u' ∈ Metric.ball Sph.x_hit.1 Sph.r_str_box := by
      by_contra hn
      let z := euc2ProdToEuc4 (u,v)
      let w := Sph.Φ_str.toEquiv z
      have hfix : Sph.Φ_str.toEquiv w = w := by
        have he := Sph.hΦ_fix_out (euc4ToEuc2Prod w).1 (euc4ToEuc2Prod w).2 hn
        rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at he
      have hz : w = z := Sph.Φ_str.toEquiv.injective hfix
      have he : u' = u := by
        change (euc4ToEuc2Prod w).1 = u
        rw [hz]; simp [z,euc4ToEuc2Prod_euc2ProdToEuc4]
      exact hn (he ▸ h)
    exact Sph.hBox_ret u' (Metric.ball_subset_closedBall hu')
  · have he := Sph.hΦ_fix_out u v h
    dsimp only [u']; rw [he,euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨hu,hclear⟩

set_option maxHeartbeats 800000 in
/-- The entire strict retained patch is clear of every torus of its own
Stage-1 label, even at normal radius one. -/
theorem cdx25B_strict_base_disj_own_torus
    {Z_body : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k)
    {u v : Euc 2} (hu : ‖u‖ < 1)
    (hclear : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u-(S1.C k).u j‖)
    (hv : ‖v‖ ≤ 1) (j : Fin (S1.C k).g) :
    ((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv) (euc2ProdToEuc4 (u,v)) ∉
      (S1.t k).torusMap j '' modelPuncturedTorus4D := by
  let F := (S1.B.base k).F (S1.ρ k)
  let z := Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u,v))
  let A : Set (Euc 2) := {u | ‖u‖ ≤ 1 ∧ ∀ m : Fin (S1.C k).g,
    (S1.δ k).1 m ≤ ‖u-(S1.C k).u m‖}
  let D := euc2ProdToEuc4 '' (A ×ˢ ClosedD2)
  obtain ⟨_,hD_eq,hRet⟩ := r2b_stage1_Aret_helpers Qv hLift S1 k
  have hz_base := cdx25B_straightening_strict Sph hu hclear (v := v)
  have hz_snd : (euc4ToEuc2Prod z).2 = v := by
    have hs := Sph.hΦ_snd (euc2ProdToEuc4 (u,v))
    change (euc4ToEuc2Prod z).2 = (euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).2 at hs
    simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using hs
  have hz : z ∈ D := ⟨euc4ToEuc2Prod z, ⟨⟨hz_base.1.le,fun m => (hz_base.2 m).le⟩,
    mem_closedBall_zero_iff.mpr (hz_snd ▸ hv)⟩,euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  intro h
  have hi : F z ∈
      (F '' (handleToEuc4 '' {p : StandardHandle |
        ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖(p.1 : Euc 2) - (S1.C k).u m‖})) ∩
      ((S1.t k).torusMap j '' modelPuncturedTorus4D) := ⟨⟨z,hD_eq ▸ hz,rfl⟩,h⟩
  rw [(S1.t k).hbase_inter_torus j] at hi
  rcases hi with ⟨_,⟨p,hp,rfl⟩,he⟩
  have hpD : handleToEuc4 p ∈ D := by
    refine ⟨(p.1.1,p.2.1),⟨⟨mem_closedBall_zero_iff.mp p.1.2,fun m => ?_⟩,p.2.2⟩,rfl⟩
    by_cases hm : m = j
    · subst m; exact hp.ge
    · have ht : ‖(S1.C k).u j-(S1.C k).u m‖ ≤
          ‖(p.1 : Euc 2)-(S1.C k).u j‖ + ‖(p.1 : Euc 2)-(S1.C k).u m‖ := by
        calc ‖(S1.C k).u j-(S1.C k).u m‖ =
            ‖((S1.C k).u j-p.1.1)+(p.1.1-(S1.C k).u m)‖ := by congr 1; abel
          _ ≤ _ := by simpa only [norm_sub_rev ((S1.C k).u j) (p.1 : Euc 2)] using norm_add_le ((S1.C k).u j-p.1.1) (p.1.1-(S1.C k).u m)
      have hp' : ‖(p.1 : Euc 2)-(S1.C k).u j‖ = (S1.δ k).1 j := hp
      have hg : (S1.δ k).1 j + (S1.δ k).1 m < ‖(S1.C k).u j-(S1.C k).u m‖ :=
        (S1.C k).size_gap (S1.δ k) (Ne.symm hm)
      linarith only [ht,hp',hg]
  have hinj : Set.InjOn F D := by
    dsimp only [D]; rw [hD_eq]
    exact ((S1.B.base k).chartOK (S1.ρ k)).2.2.2.2.1
  have heq := hinj hpD hz he
  have hueq := congrArg (fun z => (euc4ToEuc2Prod z).1) heq
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1,p.2.1))).1 = _ at hueq
  rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hueq
  exact (ne_of_gt (hz_base.2 j)) (by
    change ‖(euc4ToEuc2Prod z).1-(S1.C k).u j‖ = (S1.δ k).1 j
    rw [← hueq]; exact hp)

set_option maxHeartbeats 1000000 in
/-- Uniform exterior radius over any compact strict patch. The additional
closed obstacle may meet the retained base elsewhere; only clearance on
this compact patch is needed. -/
theorem cdx25B_strict_patch_exterior
    {Z_body : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k)
    {A : Set (Euc 2)} (hA : IsCompact A)
    (hStrict : ∀ u ∈ A, ‖u‖ < 1 ∧ ∀ j : Fin (S1.C k).g,
      (S1.δ k).1 j < ‖u-(S1.C k).u j‖)
    {Z : Set M} (hZ : IsClosed Z)
    (hClear : Disjoint
      (((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv) ''
        (euc2ProdToEuc4 '' (A ×ˢ ClosedD2))) Z) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ Sph.ε_punc ∧
      ∀ u ∈ A, ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε →
        ((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv)
          (euc2ProdToEuc4 (u,v)) ∉
            Z ∪ (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) := by
  let Fstr := (S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv
  let D := euc2ProdToEuc4 '' (A ×ˢ ClosedD2)
  let T := (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (S1.T l.1).stage.toThickened.thickening) ∪
    ⋃ j : Fin (S1.C k).g, (S1.t k).torusMap j '' modelPuncturedTorus4D
  have hT : IsClosed T :=
    (((extra05E_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
      (fun l => (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed)).union
    (isClosed_iUnion_of_finite fun j =>
      (v0_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t k).htor_cd j).continuousOn.mono ((S1.t k).htor_dom j))).isClosed)
  have hDT : Disjoint (Fstr '' D) T := by
    rw [Set.disjoint_left]
    rintro y ⟨_,⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩,rfl⟩ hy
    obtain ⟨hu1,huc⟩ := hStrict u hu
    rcases hy with hfor | hown
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hfor
      have hR : Fstr (euc2ProdToEuc4 (u,v)) ∈ S1.B.swarmRetainedBase S1.ρ k := by
        obtain ⟨_,_,hRet⟩ := r2b_stage1_Aret_helpers Qv hLift S1 k
        rw [← hRet,← cdx25B_straightening_image_retained Sph,← Set.image_comp]
        exact ⟨euc2ProdToEuc4 (u,v),⟨(u,v),⟨⟨hu1.le,fun j => (huc j).le⟩,hv⟩,rfl⟩,rfl⟩
      have hS : Fstr (euc2ProdToEuc4 (u,v)) ∈ (S1.T k).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq]; exact Or.inl hR
      exact Set.disjoint_left.mp (S1.stage1_pw l.2) hl hS
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hown
      exact cdx25B_strict_base_disj_own_torus Sph hu1 huc (mem_closedBall_zero_iff.mp hv) j hj
  have hDZ : Disjoint (Fstr '' D) (Z ∪ T) := Disjoint.union_right hClear hDT
  have hD : IsCompact D := (hA.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨U,hU,hsub,hcd,_,_⟩ := Sph.hFstr_open_dom
  let V := U ∩ Fstr ⁻¹' (Z ∪ T)ᶜ
  have hV : IsOpen V := hcd.continuousOn.isOpen_inter_preimage hU (hZ.union hT).isOpen_compl
  have hDV : D ⊆ V := by
    intro z hz
    refine ⟨?_,fun h => Set.disjoint_left.mp hDZ ⟨z,hz,rfl⟩ h⟩
    rcases hz with ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    obtain ⟨hu1,huc⟩ := hStrict u hu
    refine hsub ⟨(u,v),⟨⟨hu1.le,fun j => (huc j).le⟩,mem_closedBall_zero_iff.mpr ?_⟩,rfl⟩
    linarith [mem_closedBall_zero_iff.mp hv,Sph.hε_pos]
  obtain ⟨ρ,hρ,hρsub⟩ := hD.exists_thickening_subset_open hV hDV
  let ε := min (ρ/2) Sph.ε_punc
  have hε : 0 < ε := lt_min (half_pos hρ) Sph.hε_pos
  have hε_le : ε ≤ Sph.ε_punc := min_le_right _ _
  refine ⟨ε,hε,hε_le,fun u hu v hv hvle => ?_⟩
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
    rw [hdist,hdiff]; linarith [min_le_left (ρ/2) Sph.ε_punc]
  have hzV := hρsub hth
  rintro (hz | hz)
  · exact hzV.2 (Or.inl hz)
  · obtain ⟨l,hl⟩ := mem_iUnion.mp hz
    by_cases he : l = k
    · subst l
      rw [S1.stage1_thickening_eq] at hl
      rcases hl with hRet | hTor
      · obtain ⟨hu1,huc⟩ := hStrict u hu
        exact cdx25B_straightened_normal_outside_retained Sph ⟨hu1.le,fun j => (huc j).le⟩ hv
          (by linarith [Sph.hε_pos]) hRet
      · exact hzV.2 (Or.inr (Or.inr hTor))
    · exact hzV.2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨l,he⟩,hl⟩)))

#print axioms cdx25B_straightening_strict
#print axioms cdx25B_strict_base_disj_own_torus
#print axioms cdx25B_strict_patch_exterior
end Poincare4DModern.Core
