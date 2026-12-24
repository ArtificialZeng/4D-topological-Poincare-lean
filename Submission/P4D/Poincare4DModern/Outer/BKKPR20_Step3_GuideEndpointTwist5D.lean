import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_GuideTube5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_EuclideanNeckPrimitives5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Endpoint tangent normalization without moving the cap hits or leaving
an existing guide clearance. A compactly supported rotation in the last
two coordinates has independently prescribed positive tangent directions
at both endpoints and fixes the first two (sheet-normal) coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

private def guideRot4 (θ : ℝ) : Euc4 ≃L[ℝ] Euc4 :=
  ({ toFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,rot2Mat θ (euc4ToEuc2Prod z).2)
     invFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,rot2Mat (-θ) (euc4ToEuc2Prod z).2)
     left_inv := fun z => by
       dsimp only
       rw [euc4ToEuc2Prod_euc2ProdToEuc4,rot2Mat_neg_cancel,euc2ProdToEuc4_euc4ToEuc2Prod]
     right_inv := fun z => by
       dsimp only
       rw [euc4ToEuc2Prod_euc2ProdToEuc4]
       have h := rot2Mat_neg_cancel (-θ) (euc4ToEuc2Prod z).2
       rw [neg_neg] at h
       rw [h,euc2ProdToEuc4_euc4ToEuc2Prod]
     map_add' := fun z w => by ext i;fin_cases i <;> simp [rot2Mat,euc2ProdToEuc4,euc4ToEuc2Prod] <;> ring
     map_smul' := fun a z => by ext i;fin_cases i <;> simp [rot2Mat,euc2ProdToEuc4,euc4ToEuc2Prod] <;> ring } :
      Euc4 ≃ₗ[ℝ] Euc4).toContinuousLinearEquiv

private lemma guideRot4_norm (θ : ℝ) (z : Euc4) : ‖guideRot4 θ z‖=‖z‖ := by
  have hsq := rot2Mat_norm_sq θ (euc4ToEuc2Prod z).2
  have hnorm : ‖guideRot4 θ z‖^2=‖z‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_four,Fin.sum_univ_four]
    simp only [Real.norm_eq_abs,sq_abs]
    change z 0^2 + z 1^2 + (rot2Mat θ (euc4ToEuc2Prod z).2) 0^2 + (rot2Mat θ (euc4ToEuc2Prod z).2) 1^2 = _
    change _ = z 2^2+z 3^2 at hsq
    linarith
  nlinarith [norm_nonneg (guideRot4 θ z),norm_nonneg z]

private lemma guideRot4_zero (z : Euc4) : guideRot4 0 z=z := by
  change euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,rot2Mat 0 (euc4ToEuc2Prod z).2)=z
  rw [rot2Mat_zero,euc2ProdToEuc4_euc4ToEuc2Prod]

private lemma guideRot4_inverse (θ : ℝ) (z : Euc4) : guideRot4 (-θ) (guideRot4 θ z)=z :=
  (guideRot4 θ).symm_apply_apply z

private lemma guideRot4_joint_contDiff : ContDiff ℝ ∞ (fun q : ℝ×Euc4 => guideRot4 q.1 q.2) := by
  have h0 := (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 4)).contDiff.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ×Euc4→Euc4))
  have h1 := (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 4)).contDiff.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ×Euc4→Euc4))
  have h2 := (EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 4)).contDiff.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ×Euc4→Euc4))
  have h3 := (EuclideanSpace.proj (𝕜:=ℝ) (3:Fin 4)).contDiff.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ×Euc4→Euc4))
  have hc : ContDiff ℝ ∞ (fun q : ℝ×Euc4 => Real.cos q.1) := Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ (fun q : ℝ×Euc4 => Real.sin q.1) := Real.contDiff_sin.comp contDiff_fst
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1
  · exact (hc.mul h2).sub (hs.mul h3)
  · exact (hs.mul h2).add (hc.mul h3)

private def guideBump4 (r : ℝ) (z : Euc4) : ℝ :=
  1 - Real.smoothTransition ((4 * ‖z‖^2-r^2)/(3*r^2))

private lemma guideBump4_contDiff (r : ℝ) : ContDiff ℝ ∞ (guideBump4 r) := by
  unfold guideBump4
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).div_const _))

private lemma guideBump4_one {r : ℝ} (hr : 0<r) {z : Euc4} (hz : ‖z‖≤r/2) : guideBump4 r z=1 := by
  unfold guideBump4
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [norm_nonneg z]) (by positivity)),sub_zero]

private lemma guideBump4_zero {r : ℝ} (hr : 0<r) {z : Euc4} (hz : r≤‖z‖) : guideBump4 r z=0 := by
  unfold guideBump4
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).2 (by nlinarith)),sub_self]

private def guideTwistMap (θ r : ℝ) (c z : Euc4) : Euc4 :=
  guideRot4 (θ * guideBump4 r (z-c)) (z-c)+c

private lemma guideTwistMap_contDiff (θ r : ℝ) (c : Euc4) : ContDiff ℝ ∞ (guideTwistMap θ r c) := by
  have hsub : ContDiff ℝ ∞ (fun z : Euc4 => z-c) := contDiff_id.sub contDiff_const
  exact (guideRot4_joint_contDiff.comp ((contDiff_const.mul ((guideBump4_contDiff r).comp hsub)).prodMk hsub)).add contDiff_const

private lemma guideTwistMap_dist (θ r : ℝ) (c z : Euc4) :
    dist (guideTwistMap θ r c z) c=dist z c := by
  simp only [guideTwistMap,dist_eq_norm,add_sub_cancel_right,guideRot4_norm]

private lemma guideTwistMap_inverse (θ r : ℝ) (c z : Euc4) :
    guideTwistMap (-θ) r c (guideTwistMap θ r c z)=z := by
  unfold guideTwistMap
  rw [add_sub_cancel_right]
  have hB : guideBump4 r (guideRot4 (θ * guideBump4 r (z-c)) (z-c)) = guideBump4 r (z-c) := by
    unfold guideBump4; rw [guideRot4_norm]
  rw [hB,neg_mul,guideRot4_inverse,sub_add_cancel]

private def guideTwistHomeo (θ r : ℝ) (c : Euc4) : Euc4 ≃ₜ Euc4 where
  toFun:=guideTwistMap θ r c
  invFun:=guideTwistMap (-θ) r c
  left_inv:=guideTwistMap_inverse θ r c
  right_inv:=fun z => by simpa only [neg_neg] using guideTwistMap_inverse (-θ) r c z
  continuous_toFun:=(guideTwistMap_contDiff θ r c).continuous
  continuous_invFun:=(guideTwistMap_contDiff (-θ) r c).continuous

private lemma guideTwistMap_fixed {θ r : ℝ} (hr : 0<r) {c z : Euc4} (hz : r≤dist z c) :
    guideTwistMap θ r c z=z := by
  unfold guideTwistMap
  rw [guideBump4_zero hr (by simpa only [dist_eq_norm] using hz),mul_zero,guideRot4_zero,sub_add_cancel]

private lemma guideTwistMap_center (θ r : ℝ) (c : Euc4) : guideTwistMap θ r c c=c := by
  simp only [guideTwistMap,sub_self,map_zero,zero_add]

private lemma guideTwistMap_normal (θ r : ℝ) (c z : Euc4) :
    (euc4ToEuc2Prod (guideTwistMap θ r c z)).1=(euc4ToEuc2Prod z).1 := by
  ext i;fin_cases i <;> simp [guideTwistMap,guideRot4,euc4ToEuc2Prod,euc2ProdToEuc4]

private lemma guideTwistMap_eventually_affine (θ r : ℝ) (hr : 0<r) (c : Euc4) :
    guideTwistMap θ r c =ᶠ[𝓝 c] fun z => guideRot4 θ (z-c)+c := by
  filter_upwards [Metric.ball_mem_nhds c (half_pos hr)] with z hz
  have h : ‖z-c‖≤r/2 := by rw [←dist_eq_norm]; exact (Metric.mem_ball.mp hz).le
  simp only [guideTwistMap,guideBump4_one hr h,mul_one]

private lemma guideTwistMap_fderiv (θ r : ℝ) (hr : 0<r) (c : Euc4) :
    fderiv ℝ (guideTwistMap θ r c) c=(guideRot4 θ : Euc4→L[ℝ]Euc4) := by
  rw [(guideTwistMap_eventually_affine θ r hr c).fderiv_eq]
  have h := ((guideRot4 θ).hasFDerivAt.comp c ((hasFDerivAt_id c).sub_const c)).add_const c
  simpa using h.fderiv

private lemma step3GuideEndpoints_dist : dist (step3GuideAxisParam (-1)) (step3GuideAxisParam 1)=2 := by
  rw [dist_eq_norm,EuclideanSpace.norm_eq,Fin.sum_univ_four]
  norm_num [step3GuideAxisParam,PiLp.sub_apply,Real.norm_eq_abs]
  rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]

/-- Both endpoint tangent directions can be changed independently while
preserving the two-dimensional normal plane coordinates and all original
compact guide clearances. The derivative of the inverse sends the given
nonzero vector in the shaft tangent coordinates to positive vertical. -/
theorem exists_step3GuideEndpointTwist {ρ : ℝ} (hρ : 0<ρ) (v₀ v₁ : Euc 2) (hv₀ : v₀≠0) (hv₁ : v₁≠0) :
    ∃ (D : Euc4≃ₜEuc4) (θ₀ θ₁ : ℝ),
      ContDiff ℝ ∞ D ∧ ContDiff ℝ ∞ D.symm ∧
      D (step3GuideAxisParam (-1))=step3GuideAxisParam (-1) ∧
      D (step3GuideAxisParam 1)=step3GuideAxisParam 1 ∧
      (∀ z, (euc4ToEuc2Prod (D z)).1=(euc4ToEuc2Prod z).1) ∧
      (∃ ρ'>0, D '' Metric.thickening ρ' step3GuideAxis ⊆ Metric.thickening ρ step3GuideAxis) ∧
      (∀ z : Euc4, fderiv ℝ D.symm (step3GuideAxisParam (-1)) z =
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, rot2Mat (-θ₀) (euc4ToEuc2Prod z).2)) ∧
      (∀ z : Euc4, fderiv ℝ D.symm (step3GuideAxisParam 1) z =
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, rot2Mat (-θ₁) (euc4ToEuc2Prod z).2)) ∧
      fderiv ℝ D.symm (step3GuideAxisParam (-1)) (euc2ProdToEuc4 (0,v₀))=
        euc2ProdToEuc4 (0,WithLp.toLp 2 ![(0:ℝ),‖v₀‖]) ∧
      fderiv ℝ D.symm (step3GuideAxisParam 1) (euc2ProdToEuc4 (0,v₁))=
        euc2ProdToEuc4 (0,WithLp.toLp 2 ![(0:ℝ),‖v₁‖]) := by
  obtain ⟨θ₀,hθ₀⟩ := exists_rot2Mat_align_posY v₀ hv₀
  obtain ⟨θ₁,hθ₁⟩ := exists_rot2Mat_align_posY v₁ hv₁
  let c₀ := step3GuideAxisParam (-1)
  let c₁ := step3GuideAxisParam 1
  have hc : dist c₀ c₁=2 := step3GuideEndpoints_dist
  let r := min (ρ/2) (1/4)
  have hr : 0<r := lt_min (half_pos hρ) (by norm_num)
  have hrρ : r<ρ := (min_le_left _ _).trans_lt (by linarith)
  have hrle : r≤1/4 := min_le_right _ _
  let T₀ := guideTwistHomeo θ₀ r c₀
  let T₁ := guideTwistHomeo θ₁ r c₁
  let D := T₀.trans T₁
  have hT₀ : ContDiff ℝ ∞ T₀ := guideTwistMap_contDiff _ _ _
  have hT₀' : ContDiff ℝ ∞ T₀.symm := guideTwistMap_contDiff _ _ _
  have hT₁ : ContDiff ℝ ∞ T₁ := guideTwistMap_contDiff _ _ _
  have hT₁' : ContDiff ℝ ∞ T₁.symm := guideTwistMap_contDiff _ _ _
  have hT₀c : T₀ c₀=c₀ := guideTwistMap_center _ _ _
  have hT₁c : T₁ c₁=c₁ := guideTwistMap_center _ _ _
  have hT₀c₁ : T₀ c₁=c₁ := guideTwistMap_fixed hr (by rw [dist_comm,hc];linarith)
  have hT₁c₀ : T₁ c₀=c₀ := guideTwistMap_fixed hr (by rw [hc];linarith)
  have hT₀'c : T₀.symm c₀=c₀ := guideTwistMap_center _ _ _
  have hT₁'c : T₁.symm c₁=c₁ := guideTwistMap_center _ _ _
  have hT₁'c₀ : T₁.symm c₀=c₀ := guideTwistMap_fixed hr (by rw [hc];linarith)
  have hT₀'c₁ : T₀.symm c₁=c₁ := guideTwistMap_fixed hr (by rw [dist_comm,hc];linarith)
  have hfar (z : Euc4) (hz : dist z c₀<r) : r≤dist z c₁ := by
    have h := dist_triangle c₀ z c₁
    rw [dist_comm c₀ z,hc] at h
    linarith
  have hfar' (z : Euc4) (hz : dist z c₁<r) : r≤dist z c₀ := by
    have h := dist_triangle c₀ z c₁
    rw [dist_comm c₀ z,hc] at h
    linarith
  have hDcd : ContDiff ℝ ∞ D := hT₁.comp hT₀
  have hDcd' : ContDiff ℝ ∞ D.symm := hT₀'.comp hT₁'
  have hD'0 : fderiv ℝ D.symm c₀=(guideRot4 (-θ₀) : Euc4→L[ℝ]Euc4) := by
    have hEv : (D.symm : Euc4→Euc4)=ᶠ[𝓝 c₀] T₀.symm := by
      filter_upwards [Metric.ball_mem_nhds c₀ hr] with z hz
      change T₀.symm (T₁.symm z)=T₀.symm z
      rw [show T₁.symm z=z from guideTwistMap_fixed hr (hfar z hz)]
    rw [hEv.fderiv_eq]
    exact guideTwistMap_fderiv _ _ hr _
  have hD'1 : fderiv ℝ D.symm c₁=(guideRot4 (-θ₁) : Euc4→L[ℝ]Euc4) := by
    have hEv : (D.symm : Euc4→Euc4)=ᶠ[𝓝 c₁] T₁.symm := by
      filter_upwards [Metric.ball_mem_nhds c₁ hr] with z hz
      change T₀.symm (T₁.symm z)=T₁.symm z
      have hdist : dist (T₁.symm z) c₁=dist z c₁ := guideTwistMap_dist _ _ _ _
      rw [show T₀.symm (T₁.symm z)=T₁.symm z from guideTwistMap_fixed hr (hfar' _ (by rwa [hdist]))]
    rw [hEv.fderiv_eq]
    exact guideTwistMap_fderiv _ _ hr _
  refine ⟨D,θ₀,θ₁,hDcd,hDcd',?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change T₁ (T₀ c₀)=c₀; rw [hT₀c,hT₁c₀]
  · change T₁ (T₀ c₁)=c₁; rw [hT₀c₁,hT₁c]
  · intro z
    exact (guideTwistMap_normal θ₁ r c₁ (T₀ z)).trans (guideTwistMap_normal θ₀ r c₀ z)
  · have hAxis : D '' step3GuideAxis ⊆ Metric.thickening ρ step3GuideAxis := by
      rintro _ ⟨z,hz,rfl⟩
      have hc₀ : c₀∈step3GuideAxis := ⟨-1,by norm_num,rfl⟩
      have hc₁ : c₁∈step3GuideAxis := ⟨1,by norm_num,rfl⟩
      by_cases hz₀ : dist z c₀<r
      · have hTdist : dist (T₀ z) c₀=dist z c₀ := guideTwistMap_dist _ _ _ _
        have hfix : T₁ (T₀ z)=T₀ z := guideTwistMap_fixed hr (hfar _ (by rwa [hTdist]))
        apply Metric.mem_thickening_iff.mpr
        refine ⟨c₀,hc₀,?_⟩
        change dist (T₁ (T₀ z)) c₀<ρ
        rw [hfix,hTdist]; exact hz₀.trans hrρ
      · have hfix₀ : T₀ z=z := guideTwistMap_fixed hr (le_of_not_gt hz₀)
        by_cases hz₁ : dist z c₁<r
        · apply Metric.mem_thickening_iff.mpr
          refine ⟨c₁,hc₁,?_⟩
          change dist (T₁ (T₀ z)) c₁<ρ
          rw [hfix₀,show dist (T₁ z) c₁=dist z c₁ from guideTwistMap_dist _ _ _ _]
          exact hz₁.trans hrρ
        · have hfix₁ : T₁ z=z := guideTwistMap_fixed hr (le_of_not_gt hz₁)
          have he : D z=z := by change T₁ (T₀ z)=z; rw [hfix₀,hfix₁]
          rw [he]; exact Metric.self_subset_thickening hρ _ hz
    obtain ⟨ρ',hρ',hρ'sub⟩ := step3GuideAxis_compact.exists_thickening_subset_open
      (Metric.isOpen_thickening.preimage D.continuous) (fun z hz => hAxis ⟨z,hz,rfl⟩)
    exact ⟨ρ',hρ',by rintro _ ⟨z,hz,rfl⟩; exact hρ'sub hz⟩
  · intro z
    rw [hD'0]
    rfl
  · intro z
    rw [hD'1]
    rfl
  · rw [hD'0]
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (0,v₀))).1,
      rot2Mat (-θ₀) (euc4ToEuc2Prod (euc2ProdToEuc4 (0,v₀))).2)=_
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,hθ₀]
  · rw [hD'1]
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (0,v₁))).1,
      rot2Mat (-θ₁) (euc4ToEuc2Prod (euc2ProdToEuc4 (0,v₁))).2)=_
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,hθ₁]

#print axioms exists_step3GuideEndpointTwist
end Poincare4DModern.Outer
