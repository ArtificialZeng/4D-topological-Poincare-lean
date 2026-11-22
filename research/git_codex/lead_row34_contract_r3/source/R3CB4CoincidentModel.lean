import R3CB4WhitneyDisk
import ConnectedFingerModel

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.Row34R3.B4CoincidentModel
open Thm51Rows34.R2
open CoreReembedding.ConnectedFinger

def finger : C(Plane,FourSpace) := ⟨map 0,(contDiff_map 0).continuous⟩

def vertical : C(Plane,FourSpace) :=
  ⟨fun z => (1,z),continuous_const.prodMk continuous_id⟩

def fingerImmersion : ImmersedSurface standardAmbient finger where
  source := standardCharts Plane
  image_regular _ _ := mem_univ _
  smooth z _ := (contDiff_map 0).contDiffAt
  rank_two z _ := by
    change Function.Injective (fderiv ℝ (map 0) z)
    rw [fderiv_map]
    exact injective_derivative _ _

private theorem vertical_hasFDerivAt (z : Plane) :
    HasFDerivAt vertical (ContinuousLinearMap.inr ℝ Plane Plane) z := by
  have h : ContinuousLinearMap.inr ℝ Plane Plane =
      (0 : Plane →L[ℝ] Plane).prod (ContinuousLinearMap.id ℝ Plane) := by
    apply ContinuousLinearMap.ext
    intro p
    rfl
  rw [h]
  exact (hasFDerivAt_const (x := z) (c := (1 : Plane))).prodMk (hasFDerivAt_id z)

def verticalImmersion : ImmersedSurface standardAmbient vertical where
  source := standardCharts Plane
  image_regular _ _ := mem_univ _
  smooth _ _ := (contDiff_const.prodMk contDiff_id).contDiffAt
  rank_two z _ := by
    change Function.Injective (fderiv ℝ vertical z)
    rw [(vertical_hasFDerivAt z).fderiv]
    exact fun _ _ h => congrArg Prod.snd h

private theorem incidence (u z : Plane) :
    finger u = vertical z ↔ (u = 1 ∨ u = -1) ∧ z = 0 := by
  constructor
  · intro h
    have h1 : u.re ^ 2 = 1 := by
      simpa [finger,vertical] using congrArg (fun p : FourSpace => p.1.re) h
    have hi : u.im = 0 := by
      simpa [finger,vertical] using congrArg (fun p : FourSpace => p.1.im) h
    have hr : u.re = 1 ∨ u.re = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using h1)
    have hz : z = 0 := by
      apply Complex.ext
      · have he := congrArg (fun p : FourSpace => p.2.re) h
        simpa [finger,vertical,h1] using he.symm
      · have he := congrArg (fun p : FourSpace => p.2.im) h
        simpa [finger,vertical,hi] using he.symm
    refine ⟨?_,hz⟩
    rcases hr with hp | hm
    · exact Or.inl (Complex.ext hp hi)
    · exact Or.inr (Complex.ext (by simpa using hm) (by simpa using hi))
  · rintro ⟨rfl | rfl,rfl⟩ <;>
      apply Prod.ext <;> apply Complex.ext <;> norm_num [finger,vertical]

private def joint (u : Plane) : FourSpace →L[ℝ] FourSpace :=
  (derivative 0 u).coprod (ContinuousLinearMap.inr ℝ Plane Plane)

private theorem joint_read (u z : Plane) :
    intersectionDerivative fingerImmersion verticalImmersion u z = joint u := by
  change (fderiv ℝ (map 0) u).coprod (fderiv ℝ vertical z) = _
  rw [fderiv_map,(vertical_hasFDerivAt z).fderiv]
  rfl

private theorem joint_apply (u : Plane) (p : FourSpace) :
    joint u p = ((derivative 0 u p.1).1,(derivative 0 u p.1).2 + p.2) := by
  apply Prod.ext <;> simp [joint,ContinuousLinearMap.coprod_apply]

private theorem joint_pos_injective : Function.Injective (joint 1) := by
  intro p q h
  have h₁ := congrArg (fun v : FourSpace => v.1.re) h
  have h₂ := congrArg (fun v : FourSpace => v.1.im) h
  simp only [joint_apply] at h₁ h₂
  rw [derivative_fst_re,derivative_fst_re] at h₁
  rw [derivative_fst_im,derivative_fst_im] at h₂
  have he : p.1 = q.1 := Complex.ext (by simpa using h₁) h₂
  apply Prod.ext he
  have h₃ := congrArg Prod.snd h
  simp only [joint_apply] at h₃
  exact add_left_cancel (he ▸ h₃)

private def reflectFirstReal : FourSpace →ₗ[ℝ] FourSpace :=
  ((-1 : ℝ) • Complex.conjAe.toLinearMap).prodMap (LinearMap.id : Plane →ₗ[ℝ] Plane)

private theorem reflectFirstReal_det : reflectFirstReal.det = -1 := by
  rw [reflectFirstReal,LinearMap.det_prodMap,LinearMap.det_smul,Complex.det_conjAe,
    LinearMap.det_id,Complex.finrank_real_complex]
  norm_num

private theorem joint_neg_read :
    (joint (-1)).toLinearMap = reflectFirstReal.comp (joint 1).toLinearMap := by
  apply LinearMap.ext
  intro p
  change joint (-1) p = reflectFirstReal (joint 1 p)
  rw [joint_apply,joint_apply]
  apply Prod.ext
  · apply Complex.ext <;>
      simp [reflectFirstReal,derivative_fst_re,derivative_fst_im]
  · change (derivative 0 (-1) p.1).2 + p.2 = (derivative 0 1 p.1).2 + p.2
    congr 1
    apply Complex.ext <;>
      simp [derivative,NormalSectionLocalIndices.complexMul]

private theorem joint_pos_det_ne : (joint 1).toLinearMap.det ≠ 0 := by
  intro h
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
    (LinearMap.ker_eq_bot.mpr joint_pos_injective)

private theorem joint_det_relation : (joint (-1)).toLinearMap.det = -(joint 1).toLinearMap.det := by
  rw [joint_neg_read,LinearMap.det_comp,reflectFirstReal_det]
  ring

def firstParam (i : Fin 2) : Plane := if i = 0 then 1 else -1

def intersections : FiniteIntersections fingerImmersion verticalImmersion where
  count := 2
  first := firstParam
  second := fun _ => 0
  transverse i := by
    refine ⟨mem_univ _,mem_univ _,(incidence _ _).mpr ⟨?_,rfl⟩,?_⟩
    · fin_cases i <;> simp [firstParam]
    · rw [joint_read]
      fin_cases i <;> simp [firstParam,joint_pos_det_ne,joint_det_relation]
  complete u z := by
    rw [incidence]
    constructor
    · rintro ⟨rfl | rfl,rfl⟩
      · refine ⟨0,by simp [firstParam],fun j hj => ?_⟩
        by_contra hn
        norm_num [firstParam,hn] at hj
      · refine ⟨1,by simp [firstParam],fun j hj => ?_⟩
        fin_cases j
        · norm_num [firstParam] at hj
        · rfl
    · rintro ⟨i,⟨hi,hz⟩,_⟩
      refine ⟨?_,hz.symm⟩
      fin_cases i
      · exact Or.inl (by simpa [firstParam] using hi.symm)
      · exact Or.inr (by simpa [firstParam] using hi.symm)

private def fingerBased : BasedSurface finger (finger 0) :=
  ⟨0,Path.refl _,fun z => Path.segment 0 z⟩

private def verticalBased : BasedSurface vertical (finger 0) :=
  ⟨0,Path.segment _ _,fun z => Path.segment 0 z⟩

/-- Opposite signed, equal-labelled transverse parameter pairs can occur at
one physical point. The abstract pairing certificate alone cannot separate
the two Whitney arc endpoints. -/
theorem cancelling_pair_at_one_point :
    HasCancellingPair
      (fun i => intersectionLabel fingerBased verticalBased (intersections.first i)
        (intersections.second i) (intersections.transverse i).incidence)
      (fun i => intersectionSign fingerImmersion verticalImmersion
        (intersections.first i) (intersections.second i)) ∧
    ∀ i j, finger (intersections.first i) = finger (intersections.first j) := by
  have read (i : Fin 2) : finger (intersections.first i) = vertical 0 :=
    (intersections.transverse i).incidence
  refine ⟨?_,fun i j => (read i).trans (read j).symm⟩
  have h₀ : intersectionDerivative fingerImmersion verticalImmersion
      (intersections.first (0 : Fin 2)) (intersections.second (0 : Fin 2)) = joint 1 := by
    rw [joint_read]; rfl
  have h₁ : intersectionDerivative fingerImmersion verticalImmersion
      (intersections.first (1 : Fin 2)) (intersections.second (1 : Fin 2)) = joint (-1) := by
    rw [joint_read]; rfl
  by_cases h : 0 < (joint 1).toLinearMap.det
  · exact ⟨(0 : Fin 2),(1 : Fin 2),(fun h => by have hh := congrArg Fin.val h; norm_num at hh),Subsingleton.elim _ _,by simp [intersectionSign,h₀,h],
      by simp [intersectionSign,h₁,joint_det_relation,not_lt.mpr (neg_nonpos.mpr h.le)]⟩
  · have hn : (joint 1).toLinearMap.det < 0 := lt_of_le_of_ne (le_of_not_gt h) joint_pos_det_ne
    exact ⟨(1 : Fin 2),(0 : Fin 2),(fun h => by have hh := congrArg Fin.val h; norm_num at hh),Subsingleton.elim _ _,by simp [intersectionSign,h₁,joint_det_relation,hn],
      by simp [intersectionSign,h₀,h]⟩

end Poincare4D.Row34R3.B4CoincidentModel
