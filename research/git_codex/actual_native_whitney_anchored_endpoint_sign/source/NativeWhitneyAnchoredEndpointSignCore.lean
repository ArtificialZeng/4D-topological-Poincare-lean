import NativeWhitneyAnchoredEndpointSignLiteral
import NativeChartGlobalSignBridgeCore
import NativeChartGlobalSignBridgeDictionary
import NativeChartMixedCoefficientCore
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Manifold ContDiff Matrix
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyAnchoredEndpointSign
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel)
open ActualNativeChartGlobalSignBridge
  (nativeChartGlobalSignBridgeTarget_holds actual_global_coefficient_dictionary)
open ActualNativeChartMixedCoefficient
  (complexPairCoordinates complexSheetMatrix nativeChartPlaneFirst nativeChartSphereFirst nativeChartSphereSecond
    nativeChartSphereFrameCoefficient stdFirstSheetMatrix chart_tangentTransport)
open ActualIntersectionSign (SheetMatrix jointMatrix localSign)

private theorem ordered_axis_coefficient (u w : ℂ) :
    localSign (Matrix.of fun i j => complexPairCoordinates (0,if j = 0 then u else w) i)
      stdFirstSheetMatrix =
      ((SignType.sign (u.re * w.im - w.re * u.im) : SignType) : ℤ) := by
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0,0,1,0; 0,0,0,1; u.re,w.re,0,0; u.im,w.im,0,0]
  have hMatrix : jointMatrix
      (Matrix.of fun i j => complexPairCoordinates (0,if j = 0 then u else w) i)
      stdFirstSheetMatrix = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hDet : M.det = u.re * w.im - w.re * u.im := by
    simp [M,Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.submatrix_apply,Fin.succAbove]
    ring
  rw [localSign,hMatrix,hDet]

/-- Compute the sign in the very corner chart anchored by the two original
sheet parametrizations. The only additional sign is the original sphere
frame read in the fixed source chart. -/
theorem nativeWhitneyAnchoredEndpointSignTarget_holds :
    nativeWhitneyAnchoredEndpointSignTarget := by
  intro X ι _ _ _ _ oX S g R E i c h p y κ C
  obtain ⟨_c₀,_r,hc,hc0,_hSubS,_hSubT,_hC,_hInv,_hr,_htgt,_hDisk,_hSphere,
    hcInv,_hκInv,hκTarget,hDisk,hSphere⟩ := h
  let Q := sphereComplexCoordinates
  let L : (E2 × E2) ≃L[ℝ] (ℂ × ℂ) := Q.prodCongr Q
  have hSource : C.source = c.source := by
    change c.source ∩ c ⁻¹' univ = c.source
    simp
  have hCS : S p ∈ C.source := by rw [hSource]; exact hc
  have hcT : (0 : E2 × E2) ∈ c.target := hc0 ▸ c.map_source hc
  have hcD : MDifferentiableAt JFour CornerModel c (c.symm (0 : E2 × E2)) := by
    rw [hcInv]
    exact c.mdifferentiableAt (by simp) hc
  have hIdGerm : (c ∘ c.symm) =ᶠ[𝓝 (0 : E2 × E2)] id := by
    filter_upwards [c.open_target.mem_nhds hcT] with v hv
    exact c.right_inv hv
  have hId : mfderiv CornerModel CornerModel (c ∘ c.symm) 0 =
      mfderiv CornerModel CornerModel id 0 := hIdGerm.mfderiv_eq
  have hCancel (v : E2 × E2) :
      mfderiv JFour CornerModel c (S p) (mfderiv CornerModel JFour c.symm 0 v) = v := by
    have hChain := mfderiv_comp_apply (0 : E2 × E2) hcD
      (c.symm.mdifferentiableAt (by simp) hcT) v
    rw [hId,mfderiv_id,hcInv] at hChain
    exact hChain.symm
  obtain ⟨K,hK⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    κ.symm (by simp) hκTarget
  have hDiskForward (v : ℂ) :
      mfderiv JFour CornerModel c (S p) (mfderiv IPlane JFour g y v) = (Q.symm v,0) := by
    have hD := hDisk (Q.symm v)
    change mfderiv CornerModel JFour c.symm 0 (Q.symm v,0) =
      mfderiv IPlane JFour g y (Q (Q.symm v)) at hD
    rw [Q.apply_symm_apply] at hD
    rw [←hD]
    exact hCancel (Q.symm v,0)
  have hSphereForward (v : E2) :
      mfderiv JFour CornerModel c (S p) (mfderiv SphereModel JFour S p v) = (0,K.symm v) := by
    have hKInv : mfderiv 𝓘(ℝ,E2) SphereModel κ.symm (κ p) (K.symm v) = v :=
      (DFunLike.congr_fun hK (K.symm v)).symm.trans (K.apply_symm_apply v)
    have hS := hSphere (K.symm v)
    rw [hKInv] at hS
    rw [←hS]
    exact hCancel (0,K.symm v)
  have hLC : MDifferentiableAt CornerModel ICoord L (c (S p)) :=
    (L.contDiff.contMDiff.contMDiffAt :
      ContMDiffAt CornerModel ICoord ∞ L (c (S p))).mdifferentiableAt (by simp)
  have hDC : mfderiv JFour ICoord C (S p) =
      L.toContinuousLinearMap.comp (mfderiv JFour CornerModel c (S p)) := by
    change mfderiv JFour ICoord (L ∘ c) (S p) = _
    rw [mfderiv_comp (S p) hLC (c.mdifferentiableAt (by simp) hc),
      ContinuousLinearEquiv.mfderiv_eq]
  have hSphereC (v : E2) : nativeChartSphereFirst C S p v = (0,Q (K.symm v)) := by
    change mfderiv JFour ICoord C (S p) (mfderiv SphereModel JFour S p v) = _
    rw [hDC]
    change L (mfderiv JFour CornerModel c (S p) (mfderiv SphereModel JFour S p v)) = _
    rw [hSphereForward]
    exact Prod.ext (map_zero Q) rfl
  have hHit : S p = g y := (E i).property
  have hDiskMap : nativeChartSphereSecond C S g p y hHit = nativeChartPlaneFirst C g y := by
    apply ContinuousLinearMap.ext
    intro v
    change mfderiv JFour ICoord C (S p)
      (ActualImmersionSelfPairs.tangentTransport hHit.symm (mfderiv IPlane JFour g y v)) =
      mfderiv JFour ICoord C (g y) (mfderiv IPlane JFour g y v)
    exact congrArg (fun D => D (mfderiv IPlane JFour g y v))
      (chart_tangentTransport C hHit.symm)
  have hDiskC (v : ℂ) :
      nativeChartSphereSecond C S g p y (E i).property v = (v,0) := by
    have hPoint : mfderiv JFour ICoord C (g y) = mfderiv JFour ICoord C (S p) :=
      mfderiv_congr_point hHit.symm
    rw [hDiskMap]
    change mfderiv JFour ICoord C (g y) (mfderiv IPlane JFour g y v) = _
    rw [hPoint,hDC]
    change L (mfderiv JFour CornerModel c (S p) (mfderiv IPlane JFour g y v)) = _
    rw [hDiskForward]
    exact Prod.ext (Q.apply_symm_apply v) (map_zero Q)
  have hDiskMatrix : complexSheetMatrix (nativeChartSphereSecond C S g p y (E i).property) =
      stdFirstSheetMatrix := by
    ext row col
    change complexPairCoordinates
      (nativeChartSphereSecond C S g p y (E i).property (if col = 0 then 1 else Complex.I)) row =
      complexPairCoordinates (ContinuousLinearMap.inl ℝ ℂ ℂ (if col = 0 then 1 else Complex.I)) row
    rw [hDiskC]
    rfl
  have hGauge := nativeChartGlobalSignBridgeTarget_holds X oX C
  refine ⟨hSource,hGauge.2.1,K,hK,?_⟩
  intro u w
  rw [actual_global_coefficient_dictionary oX C S g p y (E i).property hCS]
  have hRead : nativeChartSphereFrameCoefficient C S g p y (E i).property u w =
      ((SignType.sign (anchoredSphereFrameDet K u w) : SignType) : ℤ) := by
    unfold nativeChartSphereFrameCoefficient
    rw [hDiskMatrix]
    have hSphereMatrix : (Matrix.of fun i j => complexPairCoordinates
        (nativeChartSphereFirst C S p (if j = 0 then u else w)) i : SheetMatrix) =
        Matrix.of fun i j => complexPairCoordinates
          (0,if j = 0 then Q (K.symm u) else Q (K.symm w)) i := by
      ext i j
      rw [Matrix.of_apply,Matrix.of_apply,hSphereC]
      split_ifs <;> rfl
    rw [hSphereMatrix]
    exact ordered_axis_coefficient (Q (K.symm u)) (Q (K.symm w))
  rw [hRead]

end Poincare4D.ActualNativeWhitneyAnchoredEndpointSign
#print axioms Poincare4D.ActualNativeWhitneyAnchoredEndpointSign.nativeWhitneyAnchoredEndpointSignTarget_holds
