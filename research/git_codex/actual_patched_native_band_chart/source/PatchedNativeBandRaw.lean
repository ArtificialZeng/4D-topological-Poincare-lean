import PatchedNativeBandMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualPatchedNativeBandChart
open CleanArcRealization WhitneyBoundaryRealization
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualCollarImmersionBridge

/-- A native chart for the actual already-patched band F, retaining its full
representative, genuine source restrictions and a uniform compact-axis room. -/
theorem actual_patched_native_band_chart :
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (F : FourSpace → FourSpace) (O : Set FourSpace),
    ContDiff ℝ ∞ F → IsOpen O → movingZero ⊆ O →
    (∀ t ∈ Icc (-1:ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F (boundaryAxis t)) →
    InjOn F movingZero → MapsTo F movingZero Φ.source →
    ∃ D : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞,
      (D : FourSpace → X) = Φ ∘ F ∧
      movingZero ⊆ D.source ∧ D.source ⊆ O ∧
      MapsTo F D.source Φ.source ∧
      (∀ p ∈ D.source,
        D p = Φ (F p) ∧ Φ.symm (D p) = F p ∧ Φ (Φ.symm (D p)) = D p) ∧
      ∃ ε : ℝ, 0 < ε ∧ cthickening ε movingZero ⊆ D.source
 :=
  patchedNativeBandChartTarget_holds

end Poincare4D.ActualPatchedNativeBandChart
