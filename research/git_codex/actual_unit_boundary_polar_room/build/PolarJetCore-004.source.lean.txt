import PolarLinear

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitBoundaryPolarRoom
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm

lemma polar_center (theta0 : Circle) (beta : ℂ) :
    polarParam theta0 beta nativeCenter=((theta0 : ℂ),beta) := by
  simp [polarParam,nativeCenter,ActualNativeTwistRoom.center]

lemma polar_smooth (theta0 : Circle) (beta : ℂ) :
    ContDiff ℝ ∞ (polarParam theta0 beta) := by
  have hD (i : Fin 4) : ContDiff ℝ ∞ (fun q : Four => (q i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i)
  have hp : ContDiff ℝ ∞ (fun q : Four => Complex.I*((q 0 : ℂ)-1/2)) :=
    contDiff_const.mul ((hD 0).sub contDiff_const)
  have hf : ContDiff ℝ ∞ (fun q : Four =>
      (theta0 : ℂ)*Complex.exp (Complex.I*((q 0 : ℂ)-1/2))*(1-(q 2 : ℂ))) :=
    (contDiff_const.mul hp.cexp).mul (contDiff_const.sub (hD 2))
  have hg : ContDiff ℝ ∞ (fun q : Four => beta+((q 1 : ℂ)+Complex.I*(q 3 : ℂ))) :=
    contDiff_const.add ((hD 1).add (contDiff_const.mul (hD 3)))
  exact hf.prodMk hg

/-- Differentiate the literal nonlinear map at the OLD clock centre. -/
lemma polar_hasFDerivAt (theta0 : Circle) (beta : ℂ) :
    HasFDerivAt (polarParam theta0 beta)
      (polarCLE theta0 : Four →L[ℝ] (ℂ × ℂ)) nativeCenter := by
  let D : Fin 4 → Four →L[ℝ] ℂ := fun i =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  have hD (i : Fin 4) : HasFDerivAt (fun q : Four => (q i : ℂ)) (D i) nativeCenter :=
    Complex.ofRealCLM.hasFDerivAt.comp nativeCenter (hasFDerivAt_apply i nativeCenter)
  have he := (((hD 0).sub_const (1/2)).const_mul Complex.I).cexp
  have hfirst := (he.const_mul (theta0 : ℂ)).mul ((hD 2).const_sub 1)
  have hsecond := ((hD 1).add ((hD 3).const_mul Complex.I)).const_add beta
  convert hfirst.prodMk hsecond using 1
  · rfl
  · ext q : 1
    apply Prod.ext
    · simp [D,polarCLE_apply,polarLinear,nativeCenter,ActualNativeTwistRoom.center,
        ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply,Complex.ofRealCLM_apply]
      ring
    · simp [D,polarCLE_apply,polarLinear,nativeCenter,ActualNativeTwistRoom.center,
        ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply,Complex.ofRealCLM_apply]

lemma unitBoundaryPolarJetTarget_holds : unitBoundaryPolarJetTarget := by
  intro theta0 beta
  exact ⟨{ L := polarCLE theta0
           linear := polarCLE_apply theta0
           inverse := polarCLE_inverse theta0
           smooth := polar_smooth theta0 beta
           actual_derivative := polar_hasFDerivAt theta0 beta }⟩
end Poincare4D.ActualUnitBoundaryPolarRoom
#print axioms Poincare4D.ActualUnitBoundaryPolarRoom.unitBoundaryPolarJetTarget_holds
