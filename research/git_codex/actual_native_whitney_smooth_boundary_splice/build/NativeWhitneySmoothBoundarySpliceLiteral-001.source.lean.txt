import NativeWhitneySmoothBoundarySpliceTarget

noncomputable section
set_option autoImplicit false
open Set Function Bundle Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneySmoothBoundarySplice
open ActualOpenEdgeWhitney (VFour)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneySignedEdgePaste
  (signedEdgePasteStart signedEdgePasteFinish signedEdgePasteWeight signedEdgeConvex
    signedEdgeCorner signedEdgePaste)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase lowerFrontier upperFrontier)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)

theorem nativeWhitneySmoothEdgeSplice_exact :
    nativeWhitneySmoothEdgeSpliceTarget ↔
  (∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (side : Bool) (η : ℝ) (c₀ m c₁ : ℝ → VFour),
    0 < η → η ≤ 1/8 →
    (∀ t ∈ Icc (0 : ℝ) 1, signedSpliceQuotientNonzero β side t (signedEdgePaste η c₀ m c₁ t)) →
    signedSpliceBlendNonzero β side η c₀ m c₁ →
    signedSpliceBranchGerms β side η c₀ m c₁ →
    (∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞
      (signedSpliceNative β side (smoothSignedEdgePaste η c₀ m c₁)) t) ∧
    Icc (47/96 : ℝ) (49/96) ⊆ smoothSpliceFixedRegion η ∧
    (∀ s : ℝ, EqOn (signedSpliceHomotopy η c₀ m c₁ s)
      (signedEdgePaste η c₀ m c₁) (smoothSpliceFixedRegion η)) ∧
    (∀ t, signedSpliceHomotopy η c₀ m c₁ 0 t = signedEdgePaste η c₀ m c₁ t ∧
      signedSpliceHomotopy η c₀ m c₁ 1 t = smoothSignedEdgePaste η c₀ m c₁ t) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      signedSpliceQuotientNonzero β side t (signedSpliceHomotopy η c₀ m c₁ s t)) := Iff.rfl

theorem nativeWhitneySmoothBoundarySplice_exact :
    nativeWhitneySmoothBoundarySpliceTarget ↔
  (∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j),
    (∀ side, signedSpliceBlendNonzero D.β side D.η
      (originalSpliceLeft D side) (originalSpliceMiddle D side) (originalSpliceRight D side)) →
    (∀ side, signedSpliceBranchGerms D.β side D.η
      (originalSpliceLeft D side) (originalSpliceMiddle D side) (originalSpliceRight D side)) →
    ∃ v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p)),
      (∀ t : unitInterval, v (lowerFrontier t) = originalSmoothSplice D false t.val ∧
        v (upperFrontier t) = originalSmoothSplice D true t.val) ∧
      (∀ side, ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞
        (signedSpliceNative D.β side (originalSmoothSplice D side)) t) ∧
      Icc (47/96 : ℝ) (49/96) ⊆ smoothSpliceFixedRegion D.η ∧
      Continuous (fun q : unitInterval × Frontier =>
        (⟨D.β (frontierBase q.2),originalFrontierSpliceHomotopy D v q.1 q.2⟩ :
          TangentBundle JFour X)) ∧
      Continuous (fun q : unitInterval × Frontier =>
        (⟨frontierBase q.2,Submodule.Quotient.mk (originalFrontierSpliceHomotopy D v q.1 q.2)⟩ :
          NormalTotal D.β complexLens)) ∧
      (∀ s p, (Submodule.Quotient.mk (originalFrontierSpliceHomotopy D v s p) :
        DiskNormalQuotient D.β (frontierBase p)) ≠ 0) ∧
      (∀ p, originalFrontierSpliceHomotopy D v 0 p = D.lift p ∧
        originalFrontierSpliceHomotopy D v 1 p = v p) ∧
      ∀ (s t : unitInterval), t.val ∈ smoothSpliceFixedRegion D.η →
        originalFrontierSpliceHomotopy D v s (lowerFrontier t) = D.lift (lowerFrontier t) ∧
        originalFrontierSpliceHomotopy D v s (upperFrontier t) = D.lift (upperFrontier t)) := Iff.rfl

end Poincare4D.ActualNativeWhitneySmoothBoundarySplice
#print axioms Poincare4D.ActualNativeWhitneySmoothBoundarySplice.nativeWhitneySmoothEdgeSplice_exact
#print axioms Poincare4D.ActualNativeWhitneySmoothBoundarySplice.nativeWhitneySmoothBoundarySplice_exact
