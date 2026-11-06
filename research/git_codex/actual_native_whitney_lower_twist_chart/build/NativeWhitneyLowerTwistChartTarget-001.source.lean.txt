import NativeWhitneySelectedEdgeGermTarget
import NativeWhitneyMiddleArcDataTarget
import DifferentialGeometry.Analysis.Calculus.Inverse.LocalInverse

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyLowerTwistChart
open WholeWhitneyCollar (Plane lens)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart)
open ActualNativeWhitneyCollarPaste (nativeEdgePatch)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand EdgeRegularOn)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneyOriginalPairCollarJets
  (OriginalPairEdgeJetRead originalJetLower originalJetUpper)

/-- Coordinates are ordered as time, sheet direction, old inward direction, and its complement. -/
abbrev LowerTwistSource := (ℝ × ℝ) × (ℝ × ℝ)
abbrev LowerTwistModel := 𝓘(ℝ,LowerTwistSource)

def lowerTwistCenter : LowerTwistSource := ((1/2,0),(0,0))

def lowerTwistBox (ε : ℝ) : Set LowerTwistSource :=
  (ball (1/2 : ℝ) ε ×ˢ ball (0 : ℝ) ε) ×ˢ
    (ball (0 : ℝ) ε ×ˢ ball (0 : ℝ) ε)

def lowerTwistBaseline (t s : ℝ) : LowerTwistSource := ((t,0),(s,0))

def lowerTwistSheetVector : LowerTwistSource := ((0,1),(0,0))

/-- The physical chart is obtained by applying the very same original tube to this read. -/
def lowerTwistRead (U : Plane → ℂ × ℂ) (γ ν : ℝ → ℂ) (q : LowerTwistSource) : ℂ × ℂ :=
  ((U (q.1.1,q.2.1)).1 + q.1.2 • (Complex.I * fderiv ℝ γ q.1.1 (1 : ℝ)),
   (U (q.1.1,q.2.1)).2 + q.2.2 • (Complex.I * ν q.1.1))

def nativeWhitneyLowerTwistChartTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (Γ : ℝ → CellBoundary 3)
    (e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞)
    (β : ℂ → X) (H H₀ H₁ P : Plane → X) (K : Set Plane)
    (η δ : ℝ) (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (W : Set ℂ) (A : Set X) (ρ l u : ℝ) (ν : ℝ → ℂ),
    0 < η → η ≤ 1/8 → 0 < δ → l < η/4 → 1-η/4 < u →
    ContMDiff IPlane JFour ∞ β → frontier lens ⊆ interior K →
    EqOn (β ∘ planeCoordinates.symm) H (interior K) →
    EqOn H (P ∘ seamEdgeChart false) (nativeEdgePatch false η δ) →
    let γ := e ∘ Γ
    EdgeRegularOn P (S ∘ Γ) (η/2) (1-η/2) δ →
    OriginalPairEdgeJetRead Φ (range S) false H₀ H₁ P γ ν η δ →
    nativeMiddleArcChartProperty Φ W A (range S) ρ l u (S ∘ e.symm) γ (S ∘ Γ) →
    let U : Plane → ℂ × ℂ := Φ.symm ∘ P
    let F : Plane → ℂ := planeCoordinates.symm ∘ seamEdgeChart false
    ∃ (ε : ℝ) (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞),
      0 < ε ∧ Ψ.source = lowerTwistBox ε ∧ Ψ.target ⊆ Φ.target ∧
      lowerTwistCenter ∈ Ψ.source ∧
      (∀ q, Ψ q = Φ (lowerTwistRead U γ ν q)) ∧
      (∀ q ∈ Ψ.source, lowerTwistRead U γ ν q ∈ Φ.source ∧
        (Ψ q ∈ range S ↔ q.2.1 = 0 ∧ q.2.2 = 0)) ∧
      (∀ t ∈ ball (1/2 : ℝ) ε, ∀ s ∈ ball (0 : ℝ) ε,
        (t,s) ∈ edgeBand (originalJetLower η) (originalJetUpper η) δ ∧
        seamEdgeChart false (t,s) ∈ interior K ∧
        Ψ (lowerTwistBaseline t s) = P (t,s) ∧ P (t,s) = β (F (t,s)) ∧
        Ψ.symm (P (t,s)) = lowerTwistBaseline t s) ∧
      (∀ t ∈ ball (1/2 : ℝ) ε,
        Ψ (lowerTwistBaseline t 0) = S (Γ t) ∧
        mfderiv LowerTwistModel JFour Ψ (lowerTwistBaseline t 0) lowerTwistSheetVector =
          mfderiv TubeModel JFour Φ (γ t,0) (Complex.I * fderiv ℝ γ t (1 : ℝ),0))

end Poincare4D.ActualNativeWhitneyLowerTwistChart
#print axioms Poincare4D.ActualNativeWhitneyLowerTwistChart.nativeWhitneyLowerTwistChartTarget
