import RetainedTorusParameter

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRetainedTorusMeeting
open Set Function
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (JFour)
open ActualRoundedRetainedTorus

/-- A full open-cylinder equation, through the ACTUAL source and clock maps,
identifies the two genuine native tangent planes. The local source maps and
surjectivity are produced here, not supplied as successful isomorphisms. -/
theorem cylinder_derivative_range {X:Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (σ:CellBoundary 3→X) (F:Circle × Circle→X)
    (hσ:ContMDiff sphereModel JFour ∞ σ)
    (hF:ContMDiff (circleModel.prod circleModel) JFour ∞ F)
    (a:ℝ) (ha:0<a) (ha':a<1/2) (hlt:a<1)
    (β:Circle) (θ:ℝ→ℝ) (hθ:ContDiff ℝ ∞ θ)
    (heq:∀q:Circle × heightWindow a,
      σ (cylinderPoint a hlt q)=F (torusParameter β θ a q))
    (q:Circle × heightWindow a) (hh:deriv θ q.2.val≠0) :
    LinearMap.range (mfderiv sphereModel JFour σ (cylinderPoint a hlt q)).toLinearMap=
      LinearMap.range (mfderiv (circleModel.prod circleModel) JFour F
        (torusParameter β θ a q)).toLinearMap := by
  let P:=cylinderPoint a hlt
  let R:=torusParameter β θ a
  have hP:ContMDiff (circleModel.prod 𝓘(ℝ,ℝ)) sphereModel ∞ P :=
    (ActualRetainedCylinderGeometry.nativeRetainedCylinderTarget_holds a ha ha').1
  have hR:=torusParameter_smooth β hθ a
  have hPonto:Surjective (mfderiv (circleModel.prod 𝓘(ℝ,ℝ)) sphereModel P q) :=
    (native_cylinder_local_diffeomorph
      ActualRetainedCylinderGeometry.nativeRetainedCylinderTarget_holds a ha ha' hlt q
      |>.mfderivToContinuousLinearEquiv (by simp)).surjective
  have hRonto:Surjective (mfderiv (circleModel.prod 𝓘(ℝ,ℝ)) (circleModel.prod circleModel) R q):=
    torusParameter_derivative_surjective β hθ a q hh
  have hchainP:=mfderiv_comp q (hσ.mdifferentiableAt (by simp)) (hP.mdifferentiableAt (by simp))
  have hchainR:=mfderiv_comp q (hF.mdifferentiableAt (by simp)) (hR.mdifferentiableAt (by simp))
  have hfun:σ ∘ P=F ∘ R:=funext heq
  calc
    LinearMap.range (mfderiv sphereModel JFour σ (P q)).toLinearMap =
        LinearMap.range ((mfderiv sphereModel JFour σ (P q)).comp
          (mfderiv (circleModel.prod 𝓘(ℝ,ℝ)) sphereModel P q)).toLinearMap :=
      (LinearMap.range_comp_of_range_eq_top (mfderiv sphereModel JFour σ (P q)).toLinearMap
        (LinearMap.range_eq_top.mpr hPonto)).symm
    _ = LinearMap.range ((mfderiv (circleModel.prod circleModel) JFour F (R q)).comp
          (mfderiv (circleModel.prod 𝓘(ℝ,ℝ)) (circleModel.prod circleModel) R q)).toLinearMap := by
      rw [←hchainP,hfun,hchainR]
    _ = LinearMap.range (mfderiv (circleModel.prod circleModel) JFour F (R q)).toLinearMap :=
      LinearMap.range_comp_of_range_eq_top (mfderiv (circleModel.prod circleModel) JFour F (R q)).toLinearMap
        (LinearMap.range_eq_top.mpr hRonto)
end Poincare4D.ActualRetainedTorusMeeting
