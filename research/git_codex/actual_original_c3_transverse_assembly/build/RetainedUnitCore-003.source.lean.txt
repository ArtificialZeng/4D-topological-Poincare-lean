import RetainedUnitTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalC3TransverseAssembly
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage
open ActualPhaseLiftCompression ActualThirdCoreTrack
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualTruncatedThirdCoreIncidence (TruncatedC3Source truncC3Map t₁)

/-- The actual tangent direct sum gives a NONZERO literal determinant.
No sign certificate is an input. The second source is negated only to reuse
the existing derivative-of-difference algebra; two negated columns have even parity. -/
theorem native_transverse_unit
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (S : CellBoundary 3 → X) (g : E2 → X) (p : CellBoundary 3) (x : E2)
    (ht : NativeSheetTransverse 𝓘(ℝ,E2) 𝓘(ℝ,E2) S g p x) :
    (nativeIntersectionMatrix S g p x).det ≠ 0 ∧
    (nativeIntersectionCoefficient S g p x = 1 ∨
      nativeIntersectionCoefficient S g p x = -1) := by
  obtain ⟨he,L,hL⟩ := ht
  let A : E2 →L[ℝ] ActualIntersectionSign.E4 := mfderiv 𝓘(ℝ,E2) JFour S p
  let B : E2 →L[ℝ] ActualIntersectionSign.E4 := mfderiv 𝓘(ℝ,E2) JFour g x
  let L0 : (E2 × E2) ≃L[ℝ] ActualIntersectionSign.E4 := L
  have hsum : ∀ (v w : E2),L0 (v,w)=A v+B w := by
    intro v w
    have hh := hL v w
    rw [same_point_tangent_transport (g x) (S p) he.symm] at hh
    exact hh
  let K : (E2 × E2) ≃L[ℝ] ActualIntersectionSign.E4 :=
    ((ContinuousLinearEquiv.refl ℝ E2).prodCongr (ContinuousLinearEquiv.neg ℝ)).trans L0
  have hD : A.coprod (-B)=K.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro z
    change A z.1 + (-B) z.2 = L0 (z.1,-z.2)
    rw [hsum,map_neg]
    rfl
  have hi : (A.coprod (-B)).IsInvertible := by
    rw [hD]
    exact ContinuousLinearMap.isInvertible_equiv
  have hc := ActualIntersectionSign.euclideanSheetDifferenceTarget_holds A B A B 0 0
    A.hasFDerivAt B.hasFDerivAt hi
  exact ⟨hc.2.2.1,hc.2.2.2.2⟩

end Poincare4D.ActualOriginalC3TransverseAssembly
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.native_transverse_unit
