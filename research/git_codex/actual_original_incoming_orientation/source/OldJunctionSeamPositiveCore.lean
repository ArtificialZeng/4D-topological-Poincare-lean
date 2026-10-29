import PhysicalPositiveCompatibilityCore
import OldJunctionParentCore
import OldParentSeamInverseCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Filter Metric Topology
open scoped ContDiff
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient)

section
variable (T : FiniteBranchingPlumbingTower.LevelTree)
  (v : FiniteBranchingPlumbingTower.Vertex T 2) (j : Bool)

/-- The original junction-to-outside transition, with positive determinant on every actual overlap. -/
theorem positive_old_junction_to_seam :
    positiveCompatOn (ThreeStageSmoothAtlas.jChart T v j) (ThreeStageSmoothAtlas.seamChart T v) := by
  obtain ⟨Q,hQ,hQl,hIP⟩ := oldParentSeamInverseOrientationTarget_holds T v
  have hO := ThreeStageSmoothAtlas.parentCoord_image_open T v
  apply positiveCompatOn_of_local (isOpen_physical_overlap (isOpen_jSrc _ _ j)
    (ThreeStageSmoothAtlas.isOpenEmbedding_jChart T v j).continuous (ThreeStageSmoothAtlas.isOpenEmbedding_seamChart T v))
  intro q q' h
  rcases lt_trichotomy (q : ℂ × ℂ).1.im 0 with hlt | heq | hgt
  · obtain ⟨him',hpc⟩ := ThreeStageSmoothAtlas.seam_j_par T v j q q' h.symm hlt
    have hQa : ContDiffAt ℝ ∞ Q (ThreeStageSmoothAtlas.jParent T v j q) := by
      rw [hpc]
      exact hQ.contDiffAt (hO.mem_nhds ⟨q',⟨q'.2,him'⟩,rfl⟩)
    refine ⟨Q ∘ ThreeStageSmoothAtlas.jParent T v j,hQa.comp _ (ThreeStageSmoothAtlas.cda_jParent T v j q.2 hlt),?_,?_⟩
    · apply physical_comp_det_positive
      · exact (ThreeStageSmoothAtlas.cda_jParent T v j q.2 hlt).differentiableAt (by simp)
      · exact hQa.differentiableAt (by simp)
      · exact oldJunctionParentOrientationTarget_holds T v j q ⟨q.2,hlt⟩
      · rw [hpc]
        exact hIP q' ⟨q'.2,him'⟩
    · filter_upwards [isOpen_imneg.mem_nhds hlt] with x hx hxs y he
      obtain ⟨hy,hpc'⟩ := ThreeStageSmoothAtlas.seam_j_par T v j ⟨x,hxs⟩ y he.symm hx
      change _ = Q (ThreeStageSmoothAtlas.jParent T v j x)
      rw [show ThreeStageSmoothAtlas.jParent T v j x = _ from hpc']
      exact (hQl _ ⟨y.2,hy⟩).symm
  · have hq' := ThreeStageSmoothAtlas.seam_j_child T v j q q' h.symm (Or.inl heq.ge)
    have hX : jSide j*((q : ℂ × ℂ).1.re-jTau j)<0 := by
      refine sX_neg_of_seam j ?_
      rw [← lift_re,← hq']
      exact (seamSrc_facts (ThreeStageSmoothAtlas.seamDelta_lt T v) q'.2).2.1
    refine ⟨fun x => x+jLift j,contDiffAt_id.add contDiffAt_const,?_,?_⟩
    · simp
    · filter_upwards [(isOpen_sXneg j).mem_nhds hX] with x hx hxs y he
      rw [ThreeStageSmoothAtlas.jChart_eq_seamChart T v j ⟨x,hxs⟩ hx] at he
      exact (congrArg Subtype.val (ThreeStageSmoothAtlas.injective_seamChart T v he)).symm
  · refine ⟨fun x => x+jLift j,contDiffAt_id.add contDiffAt_const,?_,?_⟩
    · simp
    · filter_upwards [isOpen_impos.mem_nhds hgt] with x hx hxs y he
      exact ThreeStageSmoothAtlas.seam_j_child T v j ⟨x,hxs⟩ y he.symm (Or.inl (le_of_lt hx))

/-- The reverse physical transition uses the SAME image-only junction inverse on the parent half. -/
theorem positive_old_seam_to_junction :
    positiveCompatOn (ThreeStageSmoothAtlas.seamChart T v) (ThreeStageSmoothAtlas.jChart T v j) := by
  obtain ⟨Q,hQ,hQl,hIP⟩ := oldJunctionParentInverseOrientationTarget_holds T v j
  obtain ⟨_,hO,_,_⟩ := ThreeStageSmoothAtlas.jParent_inverse T v j
  apply positiveCompatOn_of_local (isOpen_physical_overlap (isOpen_seamSrc _ _)
    (ThreeStageSmoothAtlas.isOpenEmbedding_seamChart T v).continuous (ThreeStageSmoothAtlas.isOpenEmbedding_jChart T v j))
  intro q' q h
  rcases lt_trichotomy (q' : ℂ × ℂ).1.im 0 with hlt | heq | hgt
  · have him := ThreeStageSmoothAtlas.seam_j_neg T v j q q' h hlt
    obtain ⟨_,hpc⟩ := ThreeStageSmoothAtlas.seam_j_par T v j q q' h him
    have hQa : ContDiffAt ℝ ∞ Q (parentCoord (T.sign 1 (T.children 1 v).1) (T.children 1 v).2 q') := by
      rw [← hpc]
      exact hQ.contDiffAt (hO.mem_nhds ⟨q,⟨q.2,him⟩,rfl⟩)
    refine ⟨Q ∘ parentCoord (T.sign 1 (T.children 1 v).1) (T.children 1 v).2,
      hQa.comp _ (contDiff_parentCoord _ _).contDiffAt,?_,?_⟩
    · apply physical_comp_det_positive
      · exact (contDiff_parentCoord _ _).differentiable (by simp) q'
      · exact hQa.differentiableAt (by simp)
      · obtain ⟨_,hre,_,hu,_,hρ⟩ := seamSrc_facts (ThreeStageSmoothAtlas.seamDelta_lt T v) q'.2
        exact parent_coordinate_det_positive _ _ ⟨hre.1.le,hre.2.le⟩
          (hu.trans (ThreeStageSmoothAtlas.seamDelta_lt T v)) hρ
      · rw [← hpc]
        exact hIP q ⟨q.2,him⟩
    · filter_upwards [isOpen_imneg.mem_nhds hlt] with x hx hxs r he
      have hr := ThreeStageSmoothAtlas.seam_j_neg T v j r ⟨x,hxs⟩ he hx
      obtain ⟨_,hpc'⟩ := ThreeStageSmoothAtlas.seam_j_par T v j r ⟨x,hxs⟩ he hr
      change _ = Q (parentCoord _ _ x)
      rw [show parentCoord (T.sign 1 (T.children 1 v).1) (T.children 1 v).2 x = ThreeStageSmoothAtlas.jParent T v j r from hpc'.symm]
      exact (hQl _ ⟨r.2,hr⟩).symm
  · have hq := ThreeStageSmoothAtlas.seam_j_child T v j q q' h (Or.inr heq.ge)
    have hX : jSide j*((q : ℂ × ℂ).1.re-jTau j)<0 := by
      refine sX_neg_of_seam j ?_
      rw [← lift_re,← hq]
      exact (seamSrc_facts (ThreeStageSmoothAtlas.seamDelta_lt T v) q'.2).2.1
    refine ⟨fun x => x-jLift j,contDiffAt_id.sub contDiffAt_const,?_,?_⟩
    · change 0 < LinearMap.det (fderiv ℝ (fun x : Ambient => id x-jLift j) (q' : Ambient)).toLinearMap
      rw [fderiv_sub_const,fderiv_id]
      change 0 < LinearMap.det (LinearMap.id : Ambient →ₗ[ℝ] Ambient)
      rw [LinearMap.det_id]
      norm_num
    · have hN : IsOpen ((fun x : ℂ × ℂ => x-jLift j) ⁻¹'
          (ThreeStageSmoothAtlas.jSW T v j ∩ {x | jSide j*(x.1.re-jTau j)<0})) :=
        ((isOpen_jSrc _ _ j).inter (isOpen_sXneg j)).preimage (continuous_id.sub continuous_const)
      have hmem : (q' : ℂ × ℂ) ∈ (fun x : ℂ × ℂ => x-jLift j) ⁻¹'
          (ThreeStageSmoothAtlas.jSW T v j ∩ {x | jSide j*(x.1.re-jTau j)<0}) := by
        change (q' : ℂ × ℂ)-jLift j ∈ ThreeStageSmoothAtlas.jSW T v j ∩ {x : ℂ × ℂ | jSide j*(x.1.re-jTau j)<0}
        rw [hq,add_sub_cancel_right]
        exact ⟨q.2,hX⟩
      filter_upwards [hN.mem_nhds hmem] with x hx hxs r he
      obtain ⟨hr,hrX⟩ := hx
      have h1 := ThreeStageSmoothAtlas.jChart_eq_seamChart T v j ⟨_,hr⟩ hrX
      have h2 : ThreeStageSmoothAtlas.seamChart T v ⟨x-jLift j+jLift j,ThreeStageSmoothAtlas.jLift_mem_seamSrc T v j hr hrX⟩ =
          ThreeStageSmoothAtlas.seamChart T v ⟨x,hxs⟩ :=
        congrArg (ThreeStageSmoothAtlas.seamChart T v) (Subtype.ext (sub_add_cancel _ _))
      exact congrArg Subtype.val (ThreeStageSmoothAtlas.injective_jChart T v j (he.symm.trans (h1.trans h2).symm))
  · refine ⟨fun x => x-jLift j,contDiffAt_id.sub contDiffAt_const,?_,?_⟩
    · change 0 < LinearMap.det (fderiv ℝ (fun x : Ambient => id x-jLift j) (q' : Ambient)).toLinearMap
      rw [fderiv_sub_const,fderiv_id]
      change 0 < LinearMap.det (LinearMap.id : Ambient →ₗ[ℝ] Ambient)
      rw [LinearMap.det_id]
      norm_num
    · filter_upwards [isOpen_impos.mem_nhds hgt] with x hx hxs r he
      have he' := ThreeStageSmoothAtlas.seam_j_child T v j r ⟨x,hxs⟩ he (Or.inr (le_of_lt hx))
      change x = _ at he'
      change _ = x-jLift j
      rw [he',add_sub_cancel_right]

end

theorem oldJunctionSeamPositiveCompatibilityTarget_holds : oldJunctionSeamPositiveCompatibilityTarget :=
  fun T v j => ⟨positive_old_junction_to_seam T v j,positive_old_seam_to_junction T v j⟩

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.oldJunctionSeamPositiveCompatibilityTarget_holds
