import NativeWhitneyTwistWholeBottomTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistWholeBottom
open WholeWhitneyCollar (lens)
open ManifoldRelativeImmersion (JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyMiddleEdgeRooms (sphereDoubleImages)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyLowerTwistChart
  (LowerTwistSource LowerTwistModel lowerTwistBaseline lowerTwistSheetVector)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistClosedBox lowerTwistOriginalSource)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitDomain lowerTwistFitSource)
open ActualNativeWhitneyGlobalIntegerTwist (GlobalIntegerTwistData lowerTwistActualDisk)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase lowerFrontier)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)

theorem nativeWhitneyTwistWholeBottom_literal : nativeWhitneyTwistWholeBottomTarget ↔ (
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (ε r₀ : ℝ) (V : Set X) (m : ℤ),
    0 < r₀ → r₀ < ε → r₀ ≤ 1/8 →
    let forbidden := g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S
    lowerTwistClosedBox r₀ ⊆ Ψ.source → Ψ '' lowerTwistClosedBox r₀ ⊆ V →
    Disjoint V forbidden →
    (∀ q ∈ Ψ.source, Ψ q ∈ range S ↔ q.2.1 = 0 ∧ q.2.2 = 0) →
    (∀ t ∈ closedBall (1/2 : ℝ) r₀, ∀ s ∈ closedBall (0 : ℝ) r₀,
      (lowerTwistOriginalSource (t,s) ∈ planeCoordinates ⁻¹' lens ↔ 0 ≤ s) ∧
      Ψ (lowerTwistBaseline t s) = D.β (lowerTwistOriginalSource (t,s)) ∧
      Ψ.symm (D.β (lowerTwistOriginalSource (t,s))) = lowerTwistBaseline t s) →
    (∀ q ∈ lowerTwistClosedBox r₀,
      Ψ q ∈ D.β '' (planeCoordinates ⁻¹' lens) ↔ q.1.2 = 0 ∧ q.2.2 = 0 ∧ 0 ≤ q.2.1) →
    (∀ t ∈ ball (1/2 : ℝ) ε,
      mfderiv LowerTwistModel JFour Ψ (lowerTwistBaseline t 0) lowerTwistSheetVector =
        mfderiv TubeModel JFour D.ΦS ((D.eS ∘ D.Γ) t,0)
          (Complex.I * fderiv ℝ (D.eS ∘ D.Γ) t (1 : ℝ),0)) →
    let r := min r₀ (1/16 : ℝ)
    0 < r ∧ r < ε ∧ r ≤ 1/16 ∧ lowerTwistClosedBox r ⊆ Ψ.source ∧
    IsCompact (Ψ '' lowerTwistClosedBox r) ∧ Ψ '' lowerTwistClosedBox r ⊆ V ∧
    (∀ t ∈ closedBall (1/2 : ℝ) r, ∀ s ∈ closedBall (0 : ℝ) r,
      (lowerTwistOriginalSource (t,s) ∈ planeCoordinates ⁻¹' lens ↔ 0 ≤ s) ∧
      Ψ (lowerTwistBaseline t s) = D.β (lowerTwistOriginalSource (t,s)) ∧
      Ψ.symm (D.β (lowerTwistOriginalSource (t,s))) = lowerTwistBaseline t s) ∧
    (∀ q ∈ lowerTwistClosedBox r,
      Ψ q ∈ D.β '' (planeCoordinates ⁻¹' lens) ↔ q.1.2 = 0 ∧ q.2.2 = 0 ∧ 0 ≤ q.2.1) ∧
    ∃ δ : ℝ, GlobalIntegerTwistData D.β Ψ r V (range S) forbidden δ m ∧
      0 < δ ∧ 3*δ ≤ r ∧
      let β' := lowerTwistActualDisk D.β Ψ δ m
      let v : ∀ p : Frontier, TangentSpace JFour (β' (frontierBase p)) := fun p =>
        tangentSpaceCast JFour (D.β (frontierBase p)) (β' (frontierBase p)) (D.lift p)
      (∀ p : Frontier, β' (frontierBase p) = D.β (frontierBase p)) ∧
      Continuous (fun p : Frontier => (⟨β' (frontierBase p),v p⟩ : TangentBundle JFour X)) ∧
      Continuous (fun p : Frontier =>
        (⟨frontierBase p,Submodule.Quotient.mk (v p)⟩ : NormalTotal β' complexLens)) ∧
      (∀ p : Frontier, (Submodule.Quotient.mk (v p) : DiskNormalQuotient β' (frontierBase p)) ≠ 0) ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        let t := 1/2+δ*(u-1/2)
        let z := lowerTwistFitSource δ (u,0)
        let p := lowerTwistBaseline t 0
        (u,0) ∈ lowerTwistFitDomain ∧ p ∈ Ψ.source ∧ β' z = Ψ p ∧ D.β z = Ψ p ∧
        ∃ a : unitInterval, a.val = t ∧ (frontierBase (lowerFrontier a)).val = z ∧
          D.lift (lowerFrontier a) = mfderiv LowerTwistModel JFour Ψ p lowerTwistSheetVector ∧
          v (lowerFrontier a) = mfderiv LowerTwistModel JFour Ψ p lowerTwistSheetVector) := Iff.rfl

end Poincare4D.ActualNativeWhitneyTwistWholeBottom
#print axioms Poincare4D.ActualNativeWhitneyTwistWholeBottom.nativeWhitneyTwistWholeBottom_literal
