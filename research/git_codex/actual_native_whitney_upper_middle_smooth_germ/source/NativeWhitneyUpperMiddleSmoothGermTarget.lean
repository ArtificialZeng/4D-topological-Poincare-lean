import NativeWhitneySmoothBoundarySpliceTarget
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyUpperMiddleSmoothGerm
open ActualOpenEdgeWhitney (VFour)
open ManifoldRelativeImmersion (JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneySignedEdgePaste (signedEdgePasteStart)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneySmoothBoundarySplice (signedSpliceSource signedSpliceNative originalSpliceMiddle)

/-- The original upper lift is smooth in the actual native bundle on the
literal selected disk axis, with the same inward read and scalar. -/
def nativeWhitneyUpperMiddleSmoothGermTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β g : ℂ → X) (R : ℝ) (Δ ν : ℝ → ℂ)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (W : Set ℂ) (U : Set X) (ρ l u σ : ℝ),
    nativeMiddleArcChartProperty Φ W U (g '' closedBall (0 : ℂ) R) ρ l u g Δ (g ∘ Δ) →
    ContDiff ℝ ∞ ν →
    (∀ t ∈ Ioo l u, β (signedSpliceSource true t) = g (Δ t)) →
    let v : ℝ → VFour := fun t => σ • mfderiv TubeModel JFour Φ (Δ t,0) (0,Complex.I * ν t)
    ∀ t ∈ Ioo l u,
      (fun s => β (signedSpliceSource true s)) =ᶠ[𝓝 t] (fun s => Φ (Δ s,0)) ∧
      ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞ (signedSpliceNative β true v) t

/-- The same protected packet supplies the chart, exact base and inward
read. The closed splice middle lies inside the actual open chart interval. -/
def nativeWhitneyProtectedUpperMiddleSmoothGermTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j),
    let a := signedEdgePasteStart D.η
    Icc a (1-a) ⊆ Ioo D.l D.u ∧
    (∀ t ∈ Ioo D.l D.u,
      ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞ (signedSpliceNative D.β true (originalSpliceMiddle D true)) t) ∧
    ∀ t ∈ Icc a (1-a),
      ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞ (signedSpliceNative D.β true (originalSpliceMiddle D true)) t

end Poincare4D.ActualNativeWhitneyUpperMiddleSmoothGerm
#print axioms Poincare4D.ActualNativeWhitneyUpperMiddleSmoothGerm.nativeWhitneyUpperMiddleSmoothGermTarget
#print axioms Poincare4D.ActualNativeWhitneyUpperMiddleSmoothGerm.nativeWhitneyProtectedUpperMiddleSmoothGermTarget
