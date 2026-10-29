import JunctionCrossPositiveTarget
import CrossParentInversePhysicalCore
import PhysicalPositiveCompatibilityCore
import OldJunctionParentCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Filter Topology
open scoped ContDiff
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient)

section
variable (T : FiniteBranchingPlumbingTower.LevelTree) (v : FiniteBranchingPlumbingTower.Vertex T 2)
  (D : ThreeStageSmoothAtlas.HalfCollarData T v) (j : Bool)

theorem positive_old_junction_to_cross :
    positiveCompatOn (ThreeStageSmoothAtlas.jChart T v j) (ThreeStageSmoothAtlas.crossChart D) := by
  apply positiveCompatOn_of_local (isOpen_physical_overlap (isOpen_jSrc _ _ j)
    (ThreeStageSmoothAtlas.isOpenEmbedding_jChart T v j).continuous (ThreeStageSmoothAtlas.isOpenEmbedding_crossChart D))
  intro q q' h
  rcases lt_trichotomy (q : Ambient).1.im 0 with hlt | heq | hgt
  · obtain ⟨him',hpc⟩ := ThreeStageSmoothAtlas.cross_j_par T v j D q q' h.symm hlt
    let F := fun x => patchCoord (T.sign 1 (T.children 1 v).1) (ThreeStageSmoothAtlas.jLab T v j) (ThreeStageSmoothAtlas.jParent T v j x)
    let G := crossParentInv (T.sign 1 (T.children 1 v).1 (T.children 1 v).2) D.c₁ D.c₂
    have hmem : F q ∈ ThreeStageSmoothAtlas.negImage D := ⟨q'.1,⟨q'.2,him'⟩,hpc.symm⟩
    have hF : ContDiffAt ℝ ∞ F q :=
      (contDiff_patchCoord _ _).contDiffAt.comp (q : Ambient) (ThreeStageSmoothAtlas.cda_jParent T v j q.2 hlt)
    have hG : ContDiffAt ℝ ∞ G (F q) :=
      (ThreeStageSmoothAtlas.contDiffOn_crossParentInvD D).contDiffAt ((ThreeStageSmoothAtlas.isOpen_negImage D).mem_nhds hmem)
    refine ⟨G ∘ F,hG.comp _ hF,?_,?_⟩
    · apply physical_comp_det_positive F G
      · exact hF.differentiableAt (by simp)
      · exact hG.differentiableAt (by simp)
      · change 0 < LinearMap.det (fderiv ℝ
          (patchCoord (T.sign 1 (T.children 1 v).1) (ThreeStageSmoothAtlas.jLab T v j) ∘ ThreeStageSmoothAtlas.jParent T v j) q).toLinearMap
        apply physical_comp_det_positive
        · exact (ThreeStageSmoothAtlas.cda_jParent T v j q.2 hlt).differentiableAt (by simp)
        · exact (contDiff_patchCoord _ _).differentiable (by simp) _
        · exact oldJunctionParentOrientationTarget_holds T v j q ⟨q.2,hlt⟩
        · rw [det_fderiv_patchCoord_eq_one]
          exact zero_lt_one
      · change 0 < LinearMap.det (fderiv ℝ G (patchCoord _ _ (ThreeStageSmoothAtlas.jParent T v j q))).toLinearMap
        rw [hpc]
        exact (oldCrossParentInverseOrientationTarget_holds T v D q' q'.2 him').1
    · filter_upwards [isOpen_imneg.mem_nhds hlt] with x hx hxs y he
      obtain ⟨hy,hpc'⟩ := ThreeStageSmoothAtlas.cross_j_par T v j D ⟨x,hxs⟩ y he.symm hx
      change _ = crossParentInv _ _ _ (patchCoord _ _ (ThreeStageSmoothAtlas.jParent T v j x))
      rw [show patchCoord (T.sign 1 (T.children 1 v).1) (ThreeStageSmoothAtlas.jLab T v j) (ThreeStageSmoothAtlas.jParent T v j x) = _ from hpc',
        ThreeStageSmoothAtlas.crossParentInv_crossParent D y.2 hy.le]
  · have hq' := ThreeStageSmoothAtlas.cross_j_child T v j D q q' h.symm (Or.inl heq.ge)
    have hqc : (q : Ambient) ∈ crossSrc D.V (ThreeStageSmoothAtlas.crossEps D) := by rw [← hq'];exact q'.2
    have hX : 0 < jSide j*((q : Ambient).1.re-jTau j) := sX_pos_of_cross j (ThreeStageSmoothAtlas.cross_facts D hqc).1
    refine ⟨id,contDiffAt_id,by simp,?_⟩
    have hN : IsOpen (crossSrc D.V (ThreeStageSmoothAtlas.crossEps D) ∩ ({x : Ambient | 0<jSide j*(x.1.re-jTau j)} ∩
        {x : Ambient | -x.1.im<2*(jSide j*(x.1.re-jTau j))})) :=
      (isOpen_crossSrc D.hV _).inter (isOpen_cone j)
    have hmem : (q : Ambient) ∈ crossSrc D.V (ThreeStageSmoothAtlas.crossEps D) ∩ ({x : Ambient | 0<jSide j*(x.1.re-jTau j)} ∩
        {x : Ambient | -x.1.im<2*(jSide j*(x.1.re-jTau j))}) :=
      ⟨hqc,hX,show -(q : Ambient).1.im<_ by rw [heq];linarith⟩
    filter_upwards [hN.mem_nhds hmem] with x hx hxs y he
    obtain ⟨hc,hX',hcone⟩ := hx
    rw [ThreeStageSmoothAtlas.jChart_eq_crossChart T v j D ⟨x,hxs⟩ hc hX' hcone.le] at he
    exact (congrArg Subtype.val ((ThreeStageSmoothAtlas.isOpenEmbedding_crossChart D).injective he)).symm
  · refine ⟨id,contDiffAt_id,by simp,?_⟩
    filter_upwards [isOpen_impos.mem_nhds hgt] with x hx hxs y he
    exact ThreeStageSmoothAtlas.cross_j_child T v j D ⟨x,hxs⟩ y he.symm (Or.inl (le_of_lt hx))

theorem positive_old_cross_to_junction :
    positiveCompatOn (ThreeStageSmoothAtlas.crossChart D) (ThreeStageSmoothAtlas.jChart T v j) := by
  obtain ⟨Q,hQ,hQl,hIP⟩ := oldJunctionParentInverseOrientationTarget_holds T v j
  obtain ⟨_,hO,_,_⟩ := ThreeStageSmoothAtlas.jParent_inverse T v j
  apply positiveCompatOn_of_local (isOpen_physical_overlap (isOpen_crossSrc D.hV _)
    (ThreeStageSmoothAtlas.isOpenEmbedding_crossChart D).continuous (ThreeStageSmoothAtlas.isOpenEmbedding_jChart T v j))
  intro q' q h
  rcases lt_trichotomy (q' : Ambient).1.im 0 with hlt | heq | hgt
  · have him := ThreeStageSmoothAtlas.cross_j_neg T v j D q q' h hlt
    obtain ⟨_,hpc⟩ := ThreeStageSmoothAtlas.cross_j_par T v j D q q' h him
    let F := fun x => patchCoordInv (T.sign 1 (T.children 1 v).1) (ThreeStageSmoothAtlas.jLab T v j)
      (crossParent (T.sign 1 (T.children 1 v).1 (T.children 1 v).2) x)
    have hpre : F q' = ThreeStageSmoothAtlas.jParent T v j q := by
      dsimp [F]
      rw [← hpc,patchCoordInv_patchCoord]
    have hQa : ContDiffAt ℝ ∞ Q (F q') := by
      rw [hpre]
      exact hQ.contDiffAt (hO.mem_nhds ⟨q,⟨q.2,him⟩,rfl⟩)
    have hF : ContDiffAt ℝ ∞ F q' :=
      (contDiff_patchCoordInv _ _).contDiffAt.comp (q' : Ambient) (cda_crossParent _ hlt.ne)
    refine ⟨Q ∘ F,hQa.comp _ hF,?_,?_⟩
    · apply physical_comp_det_positive F Q
      · exact hF.differentiableAt (by simp)
      · exact hQa.differentiableAt (by simp)
      · change 0 < LinearMap.det (fderiv ℝ
          (patchCoordInv (T.sign 1 (T.children 1 v).1) (ThreeStageSmoothAtlas.jLab T v j) ∘
            crossParent (T.sign 1 (T.children 1 v).1 (T.children 1 v).2)) q').toLinearMap
        apply physical_comp_det_positive
        · exact (cda_crossParent _ hlt.ne).differentiableAt (by simp)
        · exact (contDiff_patchCoordInv _ _).differentiable (by simp) _
        · exact (oldCrossParentInverseOrientationTarget_holds T v D q' q'.2 hlt).2
        · rw [det_fderiv_patchCoordInv_eq_one]
          exact zero_lt_one
      · rw [hpre]
        exact hIP q ⟨q.2,him⟩
    · filter_upwards [isOpen_imneg.mem_nhds hlt] with x hx hxs r he
      have hr := ThreeStageSmoothAtlas.cross_j_neg T v j D r ⟨x,hxs⟩ he hx
      obtain ⟨_,hpc'⟩ := ThreeStageSmoothAtlas.cross_j_par T v j D r ⟨x,hxs⟩ he hr
      change _ = Q (patchCoordInv _ _ (crossParent _ x))
      rw [show crossParent (T.sign 1 (T.children 1 v).1 (T.children 1 v).2) x = _ from hpc'.symm,patchCoordInv_patchCoord]
      exact (hQl _ ⟨r.2,hr⟩).symm
  · have hq := ThreeStageSmoothAtlas.cross_j_child T v j D q q' h (Or.inr heq.ge)
    have hX : 0 < jSide j*((q : Ambient).1.re-jTau j) := by
      rw [← hq]
      exact sX_pos_of_cross j (ThreeStageSmoothAtlas.cross_facts D q'.2).1
    refine ⟨id,contDiffAt_id,by simp,?_⟩
    have hN : IsOpen (ThreeStageSmoothAtlas.jSW T v j ∩ ({x : Ambient | 0<jSide j*(x.1.re-jTau j)} ∩
        {x : Ambient | -x.1.im<2*(jSide j*(x.1.re-jTau j))})) :=
      (isOpen_jSrc _ _ j).inter (isOpen_cone j)
    have hmem : (q' : Ambient) ∈ ThreeStageSmoothAtlas.jSW T v j ∩ ({x : Ambient | 0<jSide j*(x.1.re-jTau j)} ∩
        {x : Ambient | -x.1.im<2*(jSide j*(x.1.re-jTau j))}) := by
      rw [hq]
      refine ⟨q.2,hX,?_⟩
      change -(q : Ambient).1.im < 2*(jSide j*((q : Ambient).1.re-jTau j))
      rw [← hq,heq,neg_zero]
      rw [← hq] at hX
      linarith
    filter_upwards [hN.mem_nhds hmem] with x hx hxs r he
    obtain ⟨hr,hX',hcone⟩ := hx
    have h1 := ThreeStageSmoothAtlas.jChart_eq_crossChart T v j D ⟨x,hr⟩ hxs hX' hcone.le
    exact congrArg Subtype.val (ThreeStageSmoothAtlas.injective_jChart T v j (he.symm.trans h1.symm))
  · refine ⟨id,contDiffAt_id,by simp,?_⟩
    filter_upwards [isOpen_impos.mem_nhds hgt] with x hx hxs r he
    exact (ThreeStageSmoothAtlas.cross_j_child T v j D r ⟨x,hxs⟩ he (Or.inr (le_of_lt hx))).symm
end

theorem oldJunctionCrossPositiveCompatibilityTarget_holds : oldJunctionCrossPositiveCompatibilityTarget :=
  fun T v D j => ⟨positive_old_junction_to_cross T v D j,positive_old_cross_to_junction T v D j⟩

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.oldJunctionCrossPositiveCompatibilityTarget_holds
