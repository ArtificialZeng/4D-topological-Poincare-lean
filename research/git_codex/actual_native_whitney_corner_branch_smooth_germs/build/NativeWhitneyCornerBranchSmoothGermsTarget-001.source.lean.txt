import NativeWhitneySmoothBoundarySpliceTarget
import NativeWhitneyEndpointGermCoverTarget
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyCornerBranchSmoothGerms
open WholeWhitneyCollar (Plane)
open ManifoldRelativeImmersion (JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData originalPairCornerMap)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm originalPureEndpointBranch)
open ActualNativeWhitneySignedEdgePaste (signedEdgePasteFinish signedEdgeCorner)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneySmoothBoundarySplice
  (signedSpliceSource signedSpliceNative originalSpliceLeft originalSpliceRight)

/-- The actual open two-dimensional equality yields the exact real axis germ
and smoothness of the same signed old vector on its original native fibers. -/
def nativeWhitneyCornerBranchSmoothGermTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (rev side : Bool)
    (G : OriginalPairCornerData S g R Γ Δ rev) (β : ℂ → X) (η σ : ℝ),
    EndpointCornerDiskGerm G β side η →
    let q : ℝ → Plane := fun t =>
      if side then (0,seamTime rev t) else (seamTime rev t,0)
    let H := originalPairCornerMap S g Γ Δ rev G.chart
    ∀ t ∈ originalPureEndpointBranch rev η,
      (fun s => β (signedSpliceSource side s)) =ᶠ[𝓝 t] (fun s => H (q s)) ∧
      ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞
        (signedSpliceNative β side (fun s => σ • signedEdgeCorner G side s)) t

/-- On the same protected packet, the four genuine endpoint certificates
supply both splice corner branches on their full closed time intervals. -/
def nativeWhitneyProtectedCornerBranchSmoothGermsTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j),
    (∀ side : Bool, EndpointCornerDiskGerm D.G₀ D.β side D.η) →
    (∀ side : Bool, EndpointCornerDiskGerm D.G₁ D.β side D.η) →
    let b := signedEdgePasteFinish D.η
    (∀ side : Bool, ∀ t ∈ Icc (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞ (signedSpliceNative D.β side (originalSpliceLeft D side)) t) ∧
    ∀ side : Bool, ∀ t ∈ Icc (1-b) (1 : ℝ),
      ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞ (signedSpliceNative D.β side (originalSpliceRight D side)) t

end Poincare4D.ActualNativeWhitneyCornerBranchSmoothGerms
#print axioms Poincare4D.ActualNativeWhitneyCornerBranchSmoothGerms.nativeWhitneyCornerBranchSmoothGermTarget
#print axioms Poincare4D.ActualNativeWhitneyCornerBranchSmoothGerms.nativeWhitneyProtectedCornerBranchSmoothGermsTarget
