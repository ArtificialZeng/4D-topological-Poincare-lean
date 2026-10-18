import ActualNativeLocalDynamics

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeBoundaryFlow

/-- Linear coordinates on the existing ambient tangent model; no change to
W's native model with corners or its atlas. -/
def nativeLinearCoordinates :
    (Euclidean4 × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] (Euclidean4 × ℝ) :=
  ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ Euclidean4)
    (PiLp.equivOfUnique 2 ℝ (fun _:Fin 1=>ℝ))

@[simp] theorem nativeLinearCoordinates_apply (q:Euclidean4 × EuclideanSpace ℝ (Fin 1)) :
    nativeLinearCoordinates q=(q.1,q.2 0) := rfl

@[simp] theorem nativeLinearCoordinates_symm_apply (q:Euclidean4×ℝ) :
    nativeLinearCoordinates.symm q=(q.1,WithLp.toLp 2 (fun _:Fin 1=>q.2)) := rfl

/-- The native product model range is EXACTLY the closed halfspace in these
explicit coordinates. -/
theorem nativeLinearCoordinates_mem_range (q:Euclidean4×ℝ) :
    nativeLinearCoordinates.symm q∈range ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ↔ 0≤q.2 := by
  rw [ModelWithCorners.range_prod,ModelWithCorners.Boundaryless.range_eq_univ,
    range_modelWithCornersEuclideanHalfSpace]
  simp

variable {M:Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) M]

/-- At a genuine native boundary point, the normal coordinate of the actual
extended chart center vanishes. -/
theorem native_boundary_center_normal_zero (p:M)
    (hp:((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsBoundaryPoint p) :
    (nativeLinearCoordinates (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p p)).2=0 := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  have hm : extChartAt J p p∈range J := ⟨(chartAt _ p) p,rfl⟩
  have hn := (J.isBoundaryPoint_iff.mp hp).2
  have hpos : ¬0<(extChartAt J p p).2 0 := by
    intro h
    apply hn
    rw [ModelWithCorners.range_prod,interior_prod_eq,
      ModelWithCorners.Boundaryless.range_eq_univ,interior_univ,
      interior_range_modelWithCornersEuclideanHalfSpace]
    exact ⟨mem_univ _,h⟩
  have hnonneg : 0≤(extChartAt J p p).2 0 := by
    rw [ModelWithCorners.range_prod,range_modelWithCornersEuclideanHalfSpace] at hm
    exact hm.2
  exact le_antisymm (le_of_not_gt hpos) hnonneg

/-- The actual chart target contains a RELATIVE halfspace neighborhood.
No ambient ball contained in the boundary chart is assumed. -/
theorem exists_native_chart_halfspace_neighborhood (p:M) :
    ∃A:Set (Euclidean4×ℝ),IsOpen A ∧
      nativeLinearCoordinates (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p p)∈A ∧
      ∀q∈A,0≤q.2→nativeLinearCoordinates.symm q∈
        (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p).target := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  obtain ⟨s,hs,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (extChartAt_target_mem_nhdsWithin (I:=J) p)
  obtain ⟨B,hBs,hB,hpB⟩ := mem_nhds_iff.mp hs
  refine ⟨nativeLinearCoordinates.symm ⁻¹' B,hB.preimage nativeLinearCoordinates.symm.continuous,
    ?_,?_⟩
  · change nativeLinearCoordinates.symm (nativeLinearCoordinates (extChartAt J p p))∈B
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hpB
  · intro q hq hq0
    exact hsub ⟨hBs hq,(nativeLinearCoordinates_mem_range q).mpr hq0⟩
end Poincare4D.NativeBoundaryFlow
