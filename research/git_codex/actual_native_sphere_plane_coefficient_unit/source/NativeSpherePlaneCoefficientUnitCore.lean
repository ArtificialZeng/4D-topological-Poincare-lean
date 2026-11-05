import NativeSpherePlaneCoefficientUnitTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Classical Matrix
namespace Poincare4D.ActualNativeSpherePlaneCoefficientUnit
open Function
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel MixedModel MixedSpace NativeMixedSurjectiveOn)
open ActualNativeChartGlobalSignBridge
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartMixedCoefficient (sourceFrameCoordinates outwardDet_source_factor)
open ActualIntersectionSign
open ActualImmersionSelfPairs (tangentTransport)

theorem positive_frame_spans (p : CellBoundary 3) (u w : E2)
    (hframe : positiveFrame p u w) (z : E2) :
    ∃ q : R2, q 0 • u + q 1 • w = z := by
  have hdet : (sourceFrameCoordinates u w).det ≠ 0 := by
    intro hz
    unfold positiveFrame at hframe
    rw [outwardDet_source_factor, hz, mul_zero] at hframe
    exact (lt_irrefl 0) hframe
  have hsur : Surjective (sourceFrameCoordinates u w).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  obtain ⟨q, hq⟩ := hsur (euclideanCoordinates2 z)
  refine ⟨q, ?_⟩
  ext i
  have hi := congrFun hq i
  fin_cases i <;>
    simpa [Matrix.mulVec, dotProduct, sourceFrameCoordinates, Fin.sum_univ_two, mul_comm] using hi

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- The actual transverse product difference supplies every target vector.
The ordered source columns use the chosen positive sphere frame and the
standard real basis of the complex plane at the same physical hit. -/
theorem native_sphere_plane_joint_det_ne_zero
    (S : CellBoundary 3 → X) (g : ℂ → X) (p : CellBoundary 3) (y : ℂ) (h : S p = g y)
    (hS : MDifferentiableAt SphereModel JFour S p)
    (hg : MDifferentiableAt IPlane JFour g y)
    (hmix : NativeMixedSurjectiveOn g S ({(y, p)} : Set MixedSpace))
    (u w : E2) (hframe : positiveFrame p u w) :
    (jointMatrix (sphereNativeColumns S p u w) (planeNativeColumns S g p y h)).det ≠ 0 := by
  let A : E2 →L[ℝ] E4 := mfderiv SphereModel JFour S p
  let B : ℂ →L[ℝ] E4 := mfderiv IPlane JFour g y
  have hfst := mfderiv_comp (y, p) hg
    (mdifferentiableAt_fst : MDifferentiableAt MixedModel IPlane Prod.fst (y, p))
  have hsnd := mfderiv_comp (y, p) hS
    (mdifferentiableAt_snd : MDifferentiableAt MixedModel SphereModel Prod.snd (y, p))
  have hsur := hmix (y, p) (by simp) h.symm
  rw [hfst, hsnd, mfderiv_fst, mfderiv_snd] at hsur
  change Surjective (B.comp (ContinuousLinearMap.fst ℝ ℂ E2) -
    A.comp (ContinuousLinearMap.snd ℝ ℂ E2)) at hsur
  have htransport (z : ℂ) :
      tangentTransport h.symm (mfderiv IPlane JFour g y z) = mfderiv IPlane JFour g y z :=
    ActualLocalPairTransversality.tangentTransport_apply_native h.symm (B z)
  let M := jointMatrix (sphereNativeColumns S p u w) (planeNativeColumns S g p y h)
  have hmatrix : Surjective M.mulVec := by
    intro z
    obtain ⟨⟨a, b⟩, hab⟩ := hsur (euclideanCoordinates4.symm z)
    change B a - A b = euclideanCoordinates4.symm z at hab
    obtain ⟨q, hq⟩ := positive_frame_spans p u w hframe (-b)
    have ha : a.re • (1 : ℂ) + a.im • Complex.I = a := by
      apply Complex.ext <;> simp
    refine ⟨![q 0, q 1, a.re, a.im], ?_⟩
    calc
      _ = euclideanCoordinates4 (A (q 0 • u + q 1 • w) + B (a.re • 1 + a.im • Complex.I)) := by
        funext i
        simp only [map_add, map_smul]
        simp [M, jointMatrix, sphereNativeColumns, planeNativeColumns, Matrix.mulVec, dotProduct,
          Fin.sum_univ_succ, A, B, htransport]
        ac_rfl
      _ = z := by
        rw [hq, ha, map_neg, add_comm, ← sub_eq_add_neg, hab,
          ContinuousLinearEquiv.apply_symm_apply]
  exact (Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp hmatrix) |>.ne_zero

theorem nativeSpherePlaneCoefficientUnitTarget_holds : nativeSpherePlaneCoefficientUnitTarget := by
  intro X _ _ _ _ oX S g p y h hS hg hmix u w hframe
  have hdet := native_sphere_plane_joint_det_ne_zero S g p y h hS hg hmix u w hframe
  rcases nativeOrientationCorrection_unit oX (S p) with hglobal | hglobal <;>
    rcases localSign_eq_one_or_neg_one _ _ hdet with hlocal | hlocal <;>
    simp [orientedSpherePlaneCoefficient, hglobal, hlocal]

#print axioms native_sphere_plane_joint_det_ne_zero
#print axioms nativeSpherePlaneCoefficientUnitTarget_holds
end Poincare4D.ActualNativeSpherePlaneCoefficientUnit
