import ProductCoordinateCurves

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeSuspensionFlow
variable {M:Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (ModelProd Euclidean4 (EuclideanHalfSpace 1)) ℝ) M]
  [IsManifold suspensionModel ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- The exact coordinate vector is the derivative of the actual extended
chart applied to the original field. -/
theorem suspensionChartField_inverse_linear (p:M)
    (V:(z:M)→TangentSpace suspensionModel z)
    (q:SuspensionHorizontal×ℝ)
    (hq:suspensionLinearCoordinates.symm q∈
      (extChartAt suspensionModel p).target) :
    suspensionLinearCoordinates.symm (suspensionChartField p V q)=
      mfderiv suspensionModel
        𝓘(ℝ,SuspensionAmbient)
        (extChartAt suspensionModel p)
        ((extChartAt suspensionModel p).symm
          (suspensionLinearCoordinates.symm q))
        (V ((extChartAt suspensionModel p).symm
          (suspensionLinearCoordinates.symm q))) := by
  let J := suspensionModel
  let e := extChartAt J p
  let x := e.symm (suspensionLinearCoordinates.symm q)
  have hx : x∈(chartAt (ModelProd (ModelProd Euclidean4 (EuclideanHalfSpace 1)) ℝ) p).source := by
    simpa only [e,x,extChartAt_source] using e.map_target hq
  have hD := (hasMFDerivAt_extChartAt (I:=J) hx).mfderiv
  rw [hD,mfderiv_chartAt_eq_tangentCoordChange hx]
  unfold suspensionChartField
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transport a confined coordinate solution back to the ORIGINAL native
atlas. The later flow producer proves the required confinement. -/
theorem hasMFDerivAt_inverse_suspension_coordinate (p:M)
    (V:(z:M)→TangentSpace suspensionModel z)
    {γ:ℝ→SuspensionHorizontal×ℝ} {t:ℝ}
    (hγ:HasDerivAt γ (suspensionChartField p V (γ t)) t)
    (hstay:∀ᶠs in 𝓝 t,suspensionLinearCoordinates.symm (γ s)∈
      (extChartAt suspensionModel p).target) :
    HasMFDerivAt 𝓘(ℝ,ℝ) suspensionModel
      (fun s=>(extChartAt suspensionModel p).symm
        (suspensionLinearCoordinates.symm (γ s))) t
      ((1:ℝ→L[ℝ]ℝ).smulRight
        (V ((extChartAt suspensionModel p).symm
          (suspensionLinearCoordinates.symm (γ t))))) := by
  let J := suspensionModel
  let e := extChartAt J p
  let y := suspensionLinearCoordinates.symm (γ t)
  have hy:y∈e.target := by
    have hmem:t∈{s:ℝ|suspensionLinearCoordinates.symm (γ s)∈e.target} := mem_of_mem_nhds hstay
    exact hmem
  have hraw := suspensionLinearCoordinates.symm.hasFDerivAt.comp_hasDerivAt t hγ
  have hrawM : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,SuspensionAmbient)
      (fun s=>suspensionLinearCoordinates.symm (γ s)) t
      (ContinuousLinearMap.toSpanSingleton ℝ
        (suspensionLinearCoordinates.symm (suspensionChartField p V (γ t)))) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hraw.hasFDerivAt
  have hs := (mdifferentiableWithinAt_extChartAt_symm (I:=J) hy).hasMFDerivWithinAt
  have hc := (hs.comp t hrawM.hasMFDerivWithinAt
    (fun s (hs:suspensionLinearCoordinates.symm (γ s)∈e.target)=>
      extChartAt_target_subset_range (I:=J) p hs)).hasMFDerivAt hstay
  apply hc.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro a
  let r:ℝ:=a
  change mfderivWithin 𝓘(ℝ,SuspensionAmbient) J e.symm (range J) y
    (r • suspensionLinearCoordinates.symm (suspensionChartField p V (γ t))) = r • V (e.symm y)
  rw [map_smul,suspensionChartField_inverse_linear p V (γ t) hy]
  exact congrArg (fun z=>r • z) (congrArg
    (fun A:TangentSpace J (e.symm y)→L[ℝ]TangentSpace J (e.symm y)=>A (V (e.symm y)))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I:=J) hy))
end Poincare4D.NativeSuspensionFlow
