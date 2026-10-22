import OneCornerLowerTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOneCornerLowerCoefficient
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch PrescribedCornerNormalFrame
open PrescribedCornerImmersion OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

/-- The true source reflection contributes a minus sign. The explicit cast
is between equal basepoints, by 1-(1-t)=t. -/
theorem actual_reflected_native_velocity (α : ℝ → X)
    (hα : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ α) (t : ℝ) :
    tangentSpaceCast (𝓡∂ 4) (α (1-(1-t))) (α t)
      (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun σ => α (1-σ)) (1-t) 1) =
      -(mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) α t 1) := by
  let f : ℝ → ℝ := fun σ => 1-σ
  have hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ f := contMDiff_const.sub contMDiff_id
  have hd : HasFDerivAt f (-ContinuousLinearMap.id ℝ ℝ) (1-t) := by
    have H : HasFDerivAt ((fun _ : ℝ => (1:ℝ))-id)
        ((0 : ℝ →L[ℝ] ℝ)-ContinuousLinearMap.id ℝ ℝ) (1-t) :=
      (hasFDerivAt_const (1:ℝ) (1-t)).sub (hasFDerivAt_id (1-t))
    have he : ((fun _ : ℝ => (1:ℝ))-id) = f := rfl
    rw [he,zero_sub] at H
    exact H
  have hf : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) f (1-t) 1 = -1 := by
    rw [mfderiv_eq_fderiv,hd.fderiv]
    rfl
  have h := DFunLike.congr_fun (mfderiv_comp (1-t)
    (hα.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))) 1
  change mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun σ => α (1-σ)) (1-t) 1 =
    mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) α (1-(1-t))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) f (1-t) 1) at h
  rw [hf,sub_sub_cancel,map_neg] at h
  exact h

/-- The old forward arc reads as MINUS the one-corner source velocity in
its surviving original second normal coordinate. -/
theorem actual_one_corner_forward_reading
    (F : FourCornerJoins O T Q S a b A γL γR) (t : ℝ)
    (htime : 1-t ∈ Ioo (-F.width) F.width) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension t)
      (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1) =
      -firstCoordinateVelocity O T Q S a b F.C₁.chart
        (fun σ => A.arcs.leftExtension (1-σ)) (1-t) := by
  have hs : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun σ => A.arcs.leftExtension (1-σ)) :=
    A.arcs.left_smooth.comp (contMDiff_const.sub contMDiff_id)
  have hz := one_lower_corner_axis_mem F htime
  have hJ : 1-t ∈ Ioo (-2*F.C₁.radius) (2*F.C₁.radius) := hz.1
  have h := actual_first_arc_second_normal_reading O T Q S a b F.C₁.chart
    (fun σ => A.arcs.leftExtension (1-σ)) hs (1-t) (F.C₁.patch.curves_source (1-t) hJ).1
  have hv := actual_reflected_native_velocity A.arcs.leftExtension A.arcs.left_smooth t
  change mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun σ => A.arcs.leftExtension (1-σ)) (1-t) 1 = _ at hv
  erw [sub_sub_cancel,hv,map_neg] at h
  exact neg_eq_iff_eq_neg.mp h

end Poincare4D.ActualOneCornerLowerCoefficient
#print axioms Poincare4D.ActualOneCornerLowerCoefficient.actual_one_corner_forward_reading
