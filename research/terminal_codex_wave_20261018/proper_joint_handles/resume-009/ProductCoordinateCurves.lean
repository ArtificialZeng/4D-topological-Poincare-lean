import ProductChartExtension

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeSuspensionFlow
variable {M:Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (ModelProd Euclidean4 (EuclideanHalfSpace 1)) ℝ) M]
  [IsManifold suspensionModel ∞ M]

/-- Native boundary membership in ANY actual preferred chart, not only the
chart centered at the point being tested. -/
theorem suspension_chart_normal_zero_iff_boundary (p x:M)
    (hx:x∈(extChartAt suspensionModel p).source) :
    (suspensionLinearCoordinates (extChartAt suspensionModel p x)).2=0 ↔
      suspensionModel.IsBoundaryPoint x := by
  let J := suspensionModel
  have hx' : x∈(chartAt (ModelProd (ModelProd Euclidean4 (EuclideanHalfSpace 1)) ℝ) p).source := by simpa only [extChartAt_source] using hx
  have hn : 0≤(extChartAt J p x).1.2 0 := by
    have hm := extChartAt_target_subset_range (I:=J) p ((extChartAt J p).map_source hx)
    simpa only [J,suspensionModel,NativeComparisonTransport.nativeModel,ModelWithCorners.range_prod,
      ModelWithCorners.Boundaryless.range_eq_univ,range_modelWithCornersEuclideanHalfSpace,
      mem_prod,mem_univ,true_and,and_true,mem_ofPred_eq] using hm
  have hiff : J.IsInteriorPoint x ↔ 0<(extChartAt J p x).1.2 0 := by
    rw [J.isInteriorPoint_iff_of_mem_atlas (by simp : (∞:WithTop ℕ∞)≠0)
      (chart_mem_atlas (ModelProd (ModelProd Euclidean4 (EuclideanHalfSpace 1)) ℝ) p) hx']
    constructor
    · intro h
      have hr := (chartAt (ModelProd (ModelProd Euclidean4 (EuclideanHalfSpace 1)) ℝ) p).interior_extend_target_subset_interior_range (I:=J) h
      simp only [J,suspensionModel,NativeComparisonTransport.nativeModel,ModelWithCorners.range_prod,
        interior_prod_eq,ModelWithCorners.Boundaryless.range_eq_univ,interior_univ,
        interior_range_modelWithCornersEuclideanHalfSpace,mem_prod,mem_univ,true_and,and_true,
        mem_ofPred_eq] at hr
      exact hr
    · intro h
      apply (chartAt (ModelProd (ModelProd Euclidean4 (EuclideanHalfSpace 1)) ℝ) p).mem_interior_extend_target (I:=J) ((chartAt (ModelProd (ModelProd Euclidean4 (EuclideanHalfSpace 1)) ℝ) p).map_source hx')
      simp only [J,suspensionModel,NativeComparisonTransport.nativeModel,ModelWithCorners.range_prod,
        interior_prod_eq,ModelWithCorners.Boundaryless.range_eq_univ,interior_univ,
        interior_range_modelWithCornersEuclideanHalfSpace,mem_prod,mem_univ,true_and,and_true,
        mem_ofPred_eq]
      exact h
  rw [J.isBoundaryPoint_iff_not_isInteriorPoint,hiff]
  change (extChartAt J p x).1.2 0=0 ↔ ¬0<(extChartAt J p x).1.2 0
  exact ⟨fun h=>by rw [h]; exact lt_irrefl _,fun h=>le_antisymm (le_of_not_gt h) hn⟩

/-- Evaluation of the exact coordinate expression on an original point. -/
theorem suspensionChartField_at_chart (p:M)
    (V:(z:M)→TangentSpace suspensionModel z)
    (x:M) (hx:x∈(extChartAt suspensionModel p).source) :
    suspensionChartField p V (suspensionLinearCoordinates
      (extChartAt suspensionModel p x))=
    suspensionLinearCoordinates (tangentCoordChange suspensionModel x p x (V x)) := by
  unfold suspensionChartField
  rw [ContinuousLinearEquiv.symm_apply_apply,(extChartAt _ p).left_inv hx]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual chart expression is the time derivative of every native
integral curve after the specified coordinate change. -/
theorem hasDerivAt_suspension_coordinate_curve (p:M)
    (V:(z:M)→TangentSpace suspensionModel z)
    {γ:ℝ→M} {t:ℝ}
    (hγ:HasMFDerivAt 𝓘(ℝ,ℝ) suspensionModel γ t
      ((1:ℝ→L[ℝ]ℝ).smulRight (V (γ t))))
    (hsrc:γ t∈(extChartAt suspensionModel p).source) :
    HasDerivAt (fun s=>suspensionLinearCoordinates
      (extChartAt suspensionModel p (γ s)))
      (suspensionChartField p V (suspensionLinearCoordinates
        (extChartAt suspensionModel p (γ t)))) t := by
  let J := suspensionModel
  have hsrc' : γ t∈(chartAt (ModelProd (ModelProd Euclidean4 (EuclideanHalfSpace 1)) ℝ) p).source := by simpa only [extChartAt_source] using hsrc
  have hraw : HasDerivAt ((extChartAt J p) ∘ γ)
      (tangentCoordChange J (γ t) p (γ t) (V (γ t))) t := by
    rw [hasDerivAt_iff_hasFDerivAt,←hasMFDerivAt_iff_hasFDerivAt]
    apply ((hasMFDerivAt_extChartAt (I:=J) hsrc').comp t hγ).congr_mfderiv
    rw [ContinuousLinearMap.ext_iff]
    intro a
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,map_smul,
      ←one_apply_eq_self (F:=TangentSpace 𝓘(ℝ,ℝ) t→L[ℝ]TangentSpace 𝓘(ℝ,ℝ) t) a,
      ←ContinuousLinearMap.smulRight_apply,mfderiv_chartAt_eq_tangentCoordChange hsrc']
    rfl
  rw [suspensionChartField_at_chart p V (γ t) hsrc]
  exact suspensionLinearCoordinates.hasFDerivAt.comp_hasDerivAt t hraw
end Poincare4D.NativeSuspensionFlow
