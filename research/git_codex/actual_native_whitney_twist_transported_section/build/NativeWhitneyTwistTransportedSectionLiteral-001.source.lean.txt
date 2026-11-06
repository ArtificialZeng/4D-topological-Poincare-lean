import NativeWhitneyTwistTransportedSectionTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistTransportedSection
open ManifoldRelativeImmersion (IPlane JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyMiddleEdgeRooms (sphereDoubleImages)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyLowerTwistChart
  (LowerTwistSource LowerTwistModel lowerTwistBaseline lowerTwistSheetVector)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistClosedBox)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSupport lowerTwistFitSource)
open ActualNativeWhitneyGlobalIntegerTwist
  (GlobalIntegerTwistData lowerTwistActualDisk lowerTwistActualSupport)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)

theorem nativeWhitneyTwistTransportedSection_literal : nativeWhitneyTwistTransportedSectionTarget ↔ (
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (ε r δ : ℝ) (V : Set X) (m : ℤ),
    r < ε → r ≤ 1/8 → lowerTwistClosedBox r ⊆ Ψ.source →
    (∀ t ∈ ball (1/2 : ℝ) ε,
      mfderiv LowerTwistModel JFour Ψ (lowerTwistBaseline t 0) lowerTwistSheetVector =
        mfderiv TubeModel JFour D.ΦS ((D.eS ∘ D.Γ) t,0)
          (Complex.I * fderiv ℝ (D.eS ∘ D.Γ) t (1 : ℝ),0)) →
    GlobalIntegerTwistData D.β Ψ r V (range S)
      (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S) δ m →
    let β' := lowerTwistActualDisk D.β Ψ δ m
    let v : ∀ p : Frontier, TangentSpace JFour (β' (frontierBase p)) := fun p =>
      tangentSpaceCast JFour (D.β (frontierBase p)) (β' (frontierBase p)) (D.lift p)
    let Q : Frontier → NormalTotal β' complexLens :=
      fun p => ⟨frontierBase p,Submodule.Quotient.mk (v p)⟩
    (∀ p : Frontier, β' (frontierBase p) = D.β (frontierBase p)) ∧
    (∀ p : Frontier, (⟨β' (frontierBase p),v p⟩ : TangentBundle JFour X) =
      ⟨D.β (frontierBase p),D.lift p⟩) ∧
    Continuous (fun p : Frontier => (⟨β' (frontierBase p),v p⟩ : TangentBundle JFour X)) ∧
    Continuous Q ∧
    (∀ p : Frontier, (Submodule.Quotient.mk (v p) : DiskNormalQuotient β' (frontierBase p)) ≠ 0) ∧
    ∀ p : Frontier, (frontierBase p).val ∈ lowerTwistActualSupport δ →
      ∃ u : ℝ, (u,0) ∈ lowerTwistFitSupport ∧
        (frontierBase p).val = lowerTwistFitSource δ (u,0) ∧
        v p = mfderiv LowerTwistModel JFour Ψ
          (lowerTwistBaseline (1/2+δ*(u-1/2)) 0) lowerTwistSheetVector) := Iff.rfl

end Poincare4D.ActualNativeWhitneyTwistTransportedSection
#print axioms Poincare4D.ActualNativeWhitneyTwistTransportedSection.nativeWhitneyTwistTransportedSection_literal
