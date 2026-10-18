import NativeChartExtension

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeBoundaryFlow
variable {M:Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) M]
  [IsManifold ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞ M]

/-- Native boundary membership in ANY actual preferred chart, not only the
chart centered at the point being tested. -/
theorem native_chart_normal_zero_iff_boundary (p x:M)
    (hx:x∈(extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p).source) :
    (nativeLinearCoordinates (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p x)).2=0 ↔
      ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsBoundaryPoint x := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  have hx' : x∈(chartAt (ModelProd Euclidean4 (EuclideanHalfSpace 1)) p).source := by simpa only [extChartAt_source] using hx
  have hn : 0≤(extChartAt J p x).2 0 := by
    have hm := extChartAt_target_subset_range (I:=J) p ((extChartAt J p).map_source hx)
    rw [ModelWithCorners.range_prod,range_modelWithCornersEuclideanHalfSpace] at hm
    exact hm.2
  have hiff : J.IsInteriorPoint x ↔ 0<(extChartAt J p x).2 0 := by
    rw [J.isInteriorPoint_iff_of_mem_atlas (by simp : (∞:WithTop ℕ∞)≠0)
      (chart_mem_atlas (ModelProd Euclidean4 (EuclideanHalfSpace 1)) p) hx']
    constructor
    · intro h
      have hr := (chartAt (ModelProd Euclidean4 (EuclideanHalfSpace 1)) p).interior_extend_target_subset_interior_range (I:=J) h
      rw [ModelWithCorners.range_prod,interior_prod_eq,
        interior_range_modelWithCornersEuclideanHalfSpace] at hr
      exact hr.2
    · intro h
      apply (chartAt (ModelProd Euclidean4 (EuclideanHalfSpace 1)) p).mem_interior_extend_target (I:=J) ((chartAt (ModelProd Euclidean4 (EuclideanHalfSpace 1)) p).map_source hx')
      rw [ModelWithCorners.range_prod,interior_prod_eq,
        ModelWithCorners.Boundaryless.range_eq_univ,interior_univ,
        interior_range_modelWithCornersEuclideanHalfSpace]
      exact ⟨mem_univ _,h⟩
  rw [J.isBoundaryPoint_iff_not_isInteriorPoint,hiff]
  change (extChartAt J p x).2 0=0 ↔ ¬0<(extChartAt J p x).2 0
  exact ⟨fun h=>by rw [h]; exact lt_irrefl _,fun h=>le_antisymm (le_of_not_gt h) hn⟩

/-- Evaluation of the exact coordinate expression on an original point. -/
theorem nativeChartField_at_chart (p:M)
    (V:(z:M)→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (x:M) (hx:x∈(extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p).source) :
    nativeChartField p V (nativeLinearCoordinates
      (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p x))=
    nativeLinearCoordinates (tangentCoordChange ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) x p x (V x)) := by
  unfold nativeChartField
  rw [ContinuousLinearEquiv.symm_apply_apply,(extChartAt _ p).left_inv hx]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual chart expression is the time derivative of every native
integral curve after the specified coordinate change. -/
theorem hasDerivAt_native_coordinate_curve (p:M)
    (V:(z:M)→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    {γ:ℝ→M} {t:ℝ}
    (hγ:HasMFDerivAt 𝓘(ℝ,ℝ) ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) γ t
      ((1:ℝ→L[ℝ]ℝ).smulRight (V (γ t))))
    (hsrc:γ t∈(extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p).source) :
    HasDerivAt (fun s=>nativeLinearCoordinates
      (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p (γ s)))
      (nativeChartField p V (nativeLinearCoordinates
        (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p (γ t)))) t := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  have hsrc' : γ t∈(chartAt (ModelProd Euclidean4 (EuclideanHalfSpace 1)) p).source := by simpa only [extChartAt_source] using hsrc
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
  rw [nativeChartField_at_chart p V (γ t) hsrc]
  exact nativeLinearCoordinates.hasFDerivAt.comp_hasDerivAt t hraw
end Poincare4D.NativeBoundaryFlow
