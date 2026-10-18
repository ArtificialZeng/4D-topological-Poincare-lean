import NativeCoordinateCurves

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeBoundaryFlow
variable {M:Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) M]
  [IsManifold ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- The exact coordinate vector is the derivative of the actual extended
chart applied to the original field. -/
theorem nativeChartField_inverse_linear (p:M)
    (V:(z:M)→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (q:Euclidean4×ℝ)
    (hq:nativeLinearCoordinates.symm q∈
      (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p).target) :
    nativeLinearCoordinates.symm (nativeChartField p V q)=
      mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
        𝓘(ℝ,Euclidean4×EuclideanSpace ℝ (Fin 1))
        (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p)
        ((extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p).symm
          (nativeLinearCoordinates.symm q))
        (V ((extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p).symm
          (nativeLinearCoordinates.symm q))) := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let e := extChartAt J p
  let x := e.symm (nativeLinearCoordinates.symm q)
  have hx : x∈(chartAt (ModelProd Euclidean4 (EuclideanHalfSpace 1)) p).source := by
    simpa only [e,x,extChartAt_source] using e.map_target hq
  have hD := (hasMFDerivAt_extChartAt (I:=J) hx).mfderiv
  rw [hD,mfderiv_chartAt_eq_tangentCoordChange hx]
  unfold nativeChartField
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transport a confined coordinate solution back to the ORIGINAL native
atlas. The later flow producer proves the required confinement. -/
theorem hasMFDerivAt_inverse_native_coordinate (p:M)
    (V:(z:M)→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    {γ:ℝ→Euclidean4×ℝ} {t:ℝ}
    (hγ:HasDerivAt γ (nativeChartField p V (γ t)) t)
    (hstay:∀ᶠs in 𝓝 t,nativeLinearCoordinates.symm (γ s)∈
      (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p).target) :
    HasMFDerivAt 𝓘(ℝ,ℝ) ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (fun s=>(extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p).symm
        (nativeLinearCoordinates.symm (γ s))) t
      ((1:ℝ→L[ℝ]ℝ).smulRight
        (V ((extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p).symm
          (nativeLinearCoordinates.symm (γ t))))) := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let e := extChartAt J p
  let y := nativeLinearCoordinates.symm (γ t)
  have hy:y∈e.target := by
    have hmem:t∈{s:ℝ|nativeLinearCoordinates.symm (γ s)∈e.target} := mem_of_mem_nhds hstay
    exact hmem
  have hraw := nativeLinearCoordinates.symm.hasFDerivAt.comp_hasDerivAt t hγ
  have hrawM : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Euclidean4×EuclideanSpace ℝ (Fin 1))
      (fun s=>nativeLinearCoordinates.symm (γ s)) t
      (ContinuousLinearMap.toSpanSingleton ℝ
        (nativeLinearCoordinates.symm (nativeChartField p V (γ t)))) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hraw.hasFDerivAt
  have hs := (mdifferentiableWithinAt_extChartAt_symm (I:=J) hy).hasMFDerivWithinAt
  have hc := (hs.comp t hrawM.hasMFDerivWithinAt
    (fun s (hs:nativeLinearCoordinates.symm (γ s)∈e.target)=>
      extChartAt_target_subset_range (I:=J) p hs)).hasMFDerivAt hstay
  apply hc.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro a
  let r:ℝ:=a
  change mfderivWithin 𝓘(ℝ,Euclidean4×EuclideanSpace ℝ (Fin 1)) J e.symm (range J) y
    (r • nativeLinearCoordinates.symm (nativeChartField p V (γ t))) = r • V (e.symm y)
  rw [map_smul,nativeChartField_inverse_linear p V (γ t) hy]
  exact congrArg (fun z=>r • z) (congrArg
    (fun A:TangentSpace J (e.symm y)→L[ℝ]TangentSpace J (e.symm y)=>A (V (e.symm y)))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I:=J) hy))
end Poincare4D.NativeBoundaryFlow
