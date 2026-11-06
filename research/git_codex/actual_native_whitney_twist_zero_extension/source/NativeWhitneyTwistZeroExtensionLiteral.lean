import NativeWhitneyTwistZeroExtensionTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistZeroExtension
open ManifoldRelativeImmersion (JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneyMiddleEdgeRooms (sphereDoubleImages)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel)
open ActualNativeWhitneyGlobalIntegerTwist (GlobalIntegerTwistData lowerTwistActualDisk)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase circleFrontier sameSourceDiskHomeo)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualIntegerFramingObstruction (Punctured diskTrivialization IntegerLoopData integerWinding)
open ActualWhitneyBoundaryFraming (ActualBoundarySection boundaryBase HasNonzeroExtension)

theorem nativeWhitneyTwistZeroExtension_literal : nativeWhitneyTwistZeroExtensionTarget ↔ (
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (r δ : ℝ) (V : Set X) (m : ℤ)
    (hTwist : GlobalIntegerTwistData D.β Ψ r V (range S)
      (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S) δ m),
    let β' := lowerTwistActualDisk D.β Ψ δ m
    let v : ∀ p : Frontier, TangentSpace JFour (β' (frontierBase p)) := fun p =>
      tangentSpaceCast JFour (D.β (frontierBase p)) (β' (frontierBase p)) (D.lift p)
    let Q : Frontier → NormalTotal β' complexLens :=
      fun p => ⟨frontierBase p,Submodule.Quotient.mk (v p)⟩
    let e := sameSourceDiskHomeo D.χ
    let p := circleFrontier D.χ D.comparison
    ∀ (B' : SmoothNormalCoordinateData β' hTwist.smooth complexLens) (newLoop : C(Circle,Punctured)),
      Continuous Q →
      (∀ z : Frontier, (Submodule.Quotient.mk (v z) : DiskNormalQuotient β' (frontierBase z)) ≠ 0) →
      (∀ u, (newLoop u).val = (diskTrivialization B' (Q (p u))).2) →
      ∃ (σ : ActualBoundarySection β' complexLens e) (W : IntegerLoopData newLoop),
        (∀ u, (⟨boundaryBase e u,σ.value u⟩ : NormalTotal β' complexLens) = Q (p u) ∧
          (newLoop u).val = (diskTrivialization B' ⟨boundaryBase e u,σ.value u⟩).2) ∧
        W.value = integerWinding newLoop ∧
        (HasNonzeroExtension σ ↔ integerWinding newLoop = 0) ∧
        (integerWinding newLoop = 0 →
          ∃ w : ∀ z : complexLens, DiskNormalQuotient β' z,
            Continuous (fun z : complexLens => (⟨z,w z⟩ : NormalTotal β' complexLens)) ∧
            (∀ z, w z ≠ 0) ∧
            (∀ u : Circle, w (boundaryBase e u) = σ.value u) ∧
            ∀ z : Frontier, (⟨frontierBase z,w (frontierBase z)⟩ : NormalTotal β' complexLens) = Q z)) := Iff.rfl

end Poincare4D.ActualNativeWhitneyTwistZeroExtension
#print axioms Poincare4D.ActualNativeWhitneyTwistZeroExtension.nativeWhitneyTwistZeroExtension_literal
