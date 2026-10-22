import NormalPath

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff
namespace Poincare4D.ActualTriangularPlumbingIsotopy
open ActualGlobalPlumbingCompatibility

def triangularLift (A : ℂ →L[ℝ] ℂ) (B : ℂ ≃L[ℝ] ℂ) :
    (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  (show (ℂ × ℂ) ≃ₗ[ℝ] (ℂ × ℂ) from
    { toLinearMap := ((LinearMap.fst ℝ ℂ ℂ) + A.toLinearMap.comp (LinearMap.snd ℝ ℂ ℂ)).prod
        (B.toLinearMap.comp (LinearMap.snd ℝ ℂ ℂ))
      invFun := fun p => (p.1 - A (B.symm p.2),B.symm p.2)
      left_inv := by rintro ⟨u,w⟩; ext <;> simp
      right_inv := by rintro ⟨u,w⟩; ext <;> simp }).toContinuousLinearEquiv

theorem triangularLift_apply (A : ℂ →L[ℝ] ℂ) (B : ℂ ≃L[ℝ] ℂ) (u w : ℂ) :
    triangularLift A B (u,w) = (u+A w,B w) := rfl

theorem triangularLift_symm_apply (A : ℂ →L[ℝ] ℂ) (B : ℂ ≃L[ℝ] ℂ) (u w : ℂ) :
    (triangularLift A B).symm (u,w) = (u-A (B.symm w),B.symm w) := rfl

def triangularPath (C : TriangularChange) (t : ℝ) : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  triangularLift ((1-Real.smoothTransition t) • C.A) (normalPath C t)

theorem triangularPath_joint_smooth (C : TriangularChange) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => triangularPath C p.1 p.2) ∧
    ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => (triangularPath C p.1).symm p.2) := by
  have hn := normalPath_joint_smooth C
  have hsource : ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => (p.1,p.2.2)) :=
    contDiff_fst.prodMk contDiff_snd.snd
  have hs : ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => 1-Real.smoothTransition p.1) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)
  have hnf : ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => normalPath C p.1 p.2.2) := by
    simpa only [Function.comp_def] using! hn.1.comp hsource
  have hni : ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => (normalPath C p.1).symm p.2.2) := by
    simpa only [Function.comp_def] using! hn.2.comp hsource
  have hfirst : ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => p.2.1) := contDiff_snd.fst
  have hA : ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => C.A p.2.2) := by
    simpa only [Function.comp_def] using! C.A.contDiff.comp contDiff_snd.snd
  have hAi : ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => C.A ((normalPath C p.1).symm p.2.2)) := by
    simpa only [Function.comp_def] using! C.A.contDiff.comp hni
  constructor
  · change ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) =>
      (p.2.1+(1-Real.smoothTransition p.1) • C.A p.2.2,normalPath C p.1 p.2.2))
    exact (hfirst.add (hs.smul hA)).prodMk hnf
  · change ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) =>
      (p.2.1-(1-Real.smoothTransition p.1) • C.A ((normalPath C p.1).symm p.2.2),
        (normalPath C p.1).symm p.2.2))
    exact (hfirst.sub (hs.smul hAi)).prodMk hni

theorem triangularPath_before (C : TriangularChange) (t : ℝ) (ht : t ≤ 0) :
    triangularPath C t = C.Lambda := by
  apply ContinuousLinearEquiv.ext
  funext p
  rcases p with ⟨u,w⟩
  rw [triangularPath,triangularLift_apply,normalPath_before C t ht,C.formula]
  simp [Real.smoothTransition.zero_of_nonpos ht]

theorem triangularPath_after_formula (C : TriangularChange) (t : ℝ) (ht : 1 ≤ t) (u w : ℂ) :
    triangularPath C t (u,w) = (u,reflection C w) := by
  rw [triangularPath,triangularLift_apply,normalPath_after C t ht]
  simp [Real.smoothTransition.one_of_one_le ht]

theorem triangularNormalizationTarget_holds : triangularNormalizationTarget := by
  intro C
  have hj := triangularPath_joint_smooth C
  have hn := normalPath_joint_smooth C
  refine ⟨normal_det_ne_zero C,reflection_symm C,triangularPath C,hj.1,hj.2,
    triangularPath_before C,?_,?_,triangularPath_after_formula C 1 le_rfl,
    normalPath C,hn.1,hn.2,?_,normalPath_before C,normalPath_after C⟩
  · intro t ht
    apply ContinuousLinearEquiv.ext
    funext p
    rcases p with ⟨u,w⟩
    rw [triangularPath_after_formula C t ht,triangularPath_after_formula C 1 le_rfl]
  · intro t u
    rw [triangularPath,triangularLift_apply,map_zero,map_zero,add_zero]
  · intro t u w
    rfl

end Poincare4D.ActualTriangularPlumbingIsotopy
