import NativeMixedFromCoefficientLiteral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Classical Matrix

namespace Poincare4D.ActualRetainedWhitneyCorners
open Function
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel MixedModel MixedSpace NativeMixedSurjectiveOn)
open ActualNativeChartGlobalSignBridge
open ActualIntersectionSign
open ActualImmersionSelfPairs (tangentTransport)

/-- Invert the actual joint column matrix at the retained hit, then read
its solution as a plane vector and the negative of a sphere vector. -/
theorem actual_native_mixed_from_coefficient : nativeMixedFromCoefficientTarget := by
  intro X _ _ _ _ oX S g p y h u w hS hg hCoefficient
  let A : E2 →L[ℝ] E4 := mfderiv SphereModel JFour S p
  let B : ℂ →L[ℝ] E4 := mfderiv IPlane JFour g y
  let M := jointMatrix (sphereNativeColumns S p u w) (planeNativeColumns S g p y h)
  have hdet : M.det ≠ 0 := by
    intro hz
    apply hCoefficient
    change (jointMatrix (sphereNativeColumns S p u w) (planeNativeColumns S g p y h)).det = 0 at hz
    simp [orientedSpherePlaneCoefficient, localSign, hz]
  have hmatrix : Surjective M.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet))
  have htransport (z : ℂ) :
      tangentTransport h.symm (mfderiv IPlane JFour g y z) = mfderiv IPlane JFour g y z :=
    ActualLocalPairTransversality.tangentTransport_apply_native h.symm (B z)
  intro q hq _
  have hq' : q = (y, p) := Set.mem_singleton_iff.mp hq
  subst q
  have hfst := mfderiv_comp (y, p) hg
    (mdifferentiableAt_fst : MDifferentiableAt MixedModel IPlane Prod.fst (y, p))
  have hsnd := mfderiv_comp (y, p) hS
    (mdifferentiableAt_snd : MDifferentiableAt MixedModel SphereModel Prod.snd (y, p))
  rw [hfst, hsnd, mfderiv_fst, mfderiv_snd]
  change Surjective (B.comp (ContinuousLinearMap.fst ℝ ℂ E2) -
    A.comp (ContinuousLinearMap.snd ℝ ℂ E2))
  intro z
  obtain ⟨v, hv⟩ := hmatrix (euclideanCoordinates4 z)
  let a : ℂ := v 2 • (1 : ℂ) + v 3 • Complex.I
  let b : E2 := -(v 0 • u + v 1 • w)
  refine ⟨(a, b), ?_⟩
  change B a - A b = z
  have hEta : (![v 0, v 1, v 2, v 3] : Fin 4 → ℝ) = v := by
    funext k
    fin_cases k <;> rfl
  have hvec : M.mulVec v = euclideanCoordinates4 (A (v 0 • u + v 1 • w) + B a) := by
    calc
      _ = M.mulVec ![v 0, v 1, v 2, v 3] := congrArg M.mulVec hEta.symm
      _ = _ := by
        funext i
        simp only [a, map_add, map_smul]
        simp [M, jointMatrix, sphereNativeColumns, planeNativeColumns, Matrix.mulVec, dotProduct,
          Fin.sum_univ_succ, A, B, htransport]
        ac_rfl
  calc
    B a - A b = A (v 0 • u + v 1 • w) + B a := by
      rw [show b = -(v 0 • u + v 1 • w) from rfl, map_neg, sub_neg_eq_add, add_comm]
    _ = z := euclideanCoordinates4.injective (hvec.symm.trans hv)

#print axioms actual_native_mixed_from_coefficient
end Poincare4D.ActualRetainedWhitneyCorners
