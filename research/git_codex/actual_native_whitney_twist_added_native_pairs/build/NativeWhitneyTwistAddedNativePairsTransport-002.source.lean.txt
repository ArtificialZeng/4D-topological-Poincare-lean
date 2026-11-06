import NativeWhitneyTwistAddedNativePairsTarget
import TransverseParallelSlices

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistAddedNativePairs
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel)
open ActualImmersionSelfPairs (tangentTransport)
open NormalTubeParallelTransversality (isCompl_reflect_equiv)

theorem native_ranges_of_added_chart_ranges
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X]
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (d : ℂ → X) (S : CellBoundary 3 → X) (x : ℂ) (s : CellBoundary 3)
    (hd : ContMDiff IPlane JFour ∞ d) (hS : ContMDiff SphereModel JFour ∞ S)
    (h : S s = d x) (hxT : d x ∈ Ψ.target)
    (hChart : IsCompl (mfderiv IPlane LowerTwistModel (Ψ.symm ∘ d) x).range
      (mfderiv SphereModel LowerTwistModel (Ψ.symm ∘ S) s).range) :
    IsCompl (mfderiv IPlane JFour d x).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv SphereModel JFour S s)).range) := by
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour d x
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv SphereModel JFour S s
  obtain ⟨C,hC⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    Ψ.symm (by simp) hxT
  let L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] LowerTwistSource := C
  have hA : mfderiv IPlane LowerTwistModel (Ψ.symm ∘ d) x = L.toContinuousLinearMap.comp A := by
    have hChain := mfderiv_comp x (Ψ.symm.mdifferentiableAt (by simp) hxT)
      (hd.mdifferentiableAt (by simp) (x := x))
    rw [← hC] at hChain
    exact hChain
  have hsT : S s ∈ Ψ.target := h.symm ▸ hxT
  have hB : mfderiv SphereModel LowerTwistModel (Ψ.symm ∘ S) s = L.toContinuousLinearMap.comp B := by
    have hChain := mfderiv_comp s (Ψ.symm.mdifferentiableAt (by simp) hsT)
      (hS.mdifferentiableAt (by simp) (x := s))
    change _ = (mfderiv JFour LowerTwistModel Ψ.symm (S s)).comp B at hChain
    rw [h,← hC] at hChain
    exact hChain
  have hRA : (L.toContinuousLinearMap.comp A).range = A.range.map L.toLinearEquiv.toLinearMap :=
    LinearMap.range_comp _ _
  have hRB : (L.toContinuousLinearMap.comp B).range = B.range.map L.toLinearEquiv.toLinearMap :=
    LinearMap.range_comp _ _
  have hChart' : IsCompl (A.range.map L.toLinearEquiv.toLinearMap)
      (B.range.map L.toLinearEquiv.toLinearMap) := by
    rw [hA,hB] at hChart
    exact hRA ▸ hRB ▸ hChart
  have hTransport : (tangentTransport h).toContinuousLinearMap.comp B = B := by
    ext v
    exact ActualLocalPairTransversality.tangentTransport_apply_native h (B v)
  change IsCompl A.range (((tangentTransport h).toContinuousLinearMap.comp B).range)
  rw [hTransport]
  exact isCompl_reflect_equiv L.toLinearEquiv _ _ hChart'

end Poincare4D.ActualNativeWhitneyTwistAddedNativePairs
#print axioms Poincare4D.ActualNativeWhitneyTwistAddedNativePairs.native_ranges_of_added_chart_ranges
