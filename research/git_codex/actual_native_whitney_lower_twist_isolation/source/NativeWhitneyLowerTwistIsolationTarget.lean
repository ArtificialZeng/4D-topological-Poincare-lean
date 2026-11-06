import NativeWhitneyLowerTwistChartTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyLowerTwistIsolation
open WholeWhitneyCollar (Plane lens diam)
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
open ActualNativeWhitneyLowerTwistChart
  (LowerTwistSource LowerTwistModel lowerTwistCenter lowerTwistBox lowerTwistBaseline
    lowerTwistSheetVector lowerTwistRead nativeWhitneyLowerTwistChartTarget)

def lowerTwistOriginalSource : Plane → ℂ := planeCoordinates.symm ∘ seamEdgeChart false

def lowerTwistDiskRoom (ε : ℝ) : Set ℂ :=
  lowerTwistOriginalSource '' (ball (1/2 : ℝ) ε ×ˢ ball (0 : ℝ) ε)

def lowerTwistClosedBox (r : ℝ) : Set LowerTwistSource :=
  (closedBall (1/2 : ℝ) r ×ˢ closedBall (0 : ℝ) r) ×ˢ
    (closedBall (0 : ℝ) r ×ˢ closedBall (0 : ℝ) r)

def lowerTwistOriginalBoundaryClean {X : Type} (β : ℂ → X) : Prop :=
  ∀ z ∈ planeCoordinates ⁻¹' frontier lens, ∀ y ∈ planeCoordinates ⁻¹' lens,
    β z = β y → z = y

def LowerTwistIsolationData {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (β : ℂ → X) (ε : ℝ)
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (tubeTarget forbidden : Set X) : Prop :=
  ∃ (r : ℝ) (V : Set X),
    0 < r ∧ r < ε ∧ r ≤ 1/8 ∧
    IsOpen V ∧ β (planeCoordinates.symm (diam (1/2))) ∈ V ∧ V ⊆ tubeTarget ∧
    Disjoint V (β '' ((planeCoordinates ⁻¹' lens) \ lowerTwistDiskRoom ε)) ∧
    Disjoint V forbidden ∧ lowerTwistClosedBox r ⊆ Ψ.source ∧
    IsCompact (Ψ '' lowerTwistClosedBox r) ∧ Ψ '' lowerTwistClosedBox r ⊆ V ∧
    (∀ t ∈ closedBall (1/2 : ℝ) r, ∀ s ∈ closedBall (0 : ℝ) r,
      (lowerTwistOriginalSource (t,s) ∈ planeCoordinates ⁻¹' lens ↔ 0 ≤ s) ∧
      Ψ (lowerTwistBaseline t s) = β (lowerTwistOriginalSource (t,s)) ∧
      Ψ.symm (β (lowerTwistOriginalSource (t,s))) = lowerTwistBaseline t s) ∧
    ∀ q ∈ lowerTwistClosedBox r,
      Ψ q ∈ β '' (planeCoordinates ⁻¹' lens) ↔ q.1.2 = 0 ∧ q.2.2 = 0 ∧ 0 ≤ q.2.1

/-- Isolate the same already selected chart using the literal original clean disk. -/
def nativeWhitneyLowerTwistIsolationTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (ε : ℝ)
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (tubeTarget forbidden : Set X),
    Continuous β → lowerTwistOriginalBoundaryClean β → 0 < ε →
    Ψ.source = lowerTwistBox ε → Ψ.target ⊆ tubeTarget → IsOpen tubeTarget →
    Disjoint tubeTarget forbidden →
    (∀ t ∈ ball (1/2 : ℝ) ε, ∀ s ∈ ball (0 : ℝ) ε,
      Ψ (lowerTwistBaseline t s) = β (lowerTwistOriginalSource (t,s)) ∧
      Ψ.symm (β (lowerTwistOriginalSource (t,s))) = lowerTwistBaseline t s) →
    LowerTwistIsolationData β ε Ψ tubeTarget forbidden

/-- Consume the exact original chart supplier and retain every chart read. -/
def nativeWhitneyOriginalLowerTwistIsolationTarget : Prop :=
  nativeWhitneyLowerTwistChartTarget →
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (Γ : ℝ → CellBoundary 3)
    (e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞)
    (β : ℂ → X) (H H₀ H₁ P : Plane → X) (K : Set Plane)
    (η δ : ℝ) (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (W : Set ℂ) (A : Set X) (ρ l u : ℝ) (ν : ℝ → ℂ) (forbidden : Set X),
    0 < η → η ≤ 1/8 → 0 < δ → l < η/4 → 1-η/4 < u →
    ContMDiff IPlane JFour ∞ β → frontier lens ⊆ interior K →
    EqOn (β ∘ planeCoordinates.symm) H (interior K) →
    EqOn H (P ∘ seamEdgeChart false) (nativeEdgePatch false η δ) →
    let γ := e ∘ Γ
    EdgeRegularOn P (S ∘ Γ) (η/2) (1-η/2) δ →
    OriginalPairEdgeJetRead Φ (range S) false H₀ H₁ P γ ν η δ →
    nativeMiddleArcChartProperty Φ W A (range S) ρ l u (S ∘ e.symm) γ (S ∘ Γ) →
    lowerTwistOriginalBoundaryClean β → Disjoint Φ.target forbidden →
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
          mfderiv TubeModel JFour Φ (γ t,0) (Complex.I * fderiv ℝ γ t (1 : ℝ),0)) ∧
      LowerTwistIsolationData β ε Ψ Φ.target forbidden

end Poincare4D.ActualNativeWhitneyLowerTwistIsolation
#print axioms Poincare4D.ActualNativeWhitneyLowerTwistIsolation.nativeWhitneyLowerTwistIsolationTarget
#print axioms Poincare4D.ActualNativeWhitneyLowerTwistIsolation.nativeWhitneyOriginalLowerTwistIsolationTarget
