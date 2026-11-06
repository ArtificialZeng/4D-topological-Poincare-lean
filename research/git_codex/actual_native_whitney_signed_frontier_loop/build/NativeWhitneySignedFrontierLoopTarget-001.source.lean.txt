import NativeWhitneySameFreeCoordinatesTarget
import BoundaryNativeGluing
import WholeBoundarySectionConsumers
import PuncturedPhase

noncomputable section
set_option autoImplicit false
open Set Function Bundle Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneySignedFrontierLoop
open WholeWhitneyCollar (Lens BoundaryComparison)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualWhitneyCircle (ClosedDisk)
open ActualWholeWhitneyBoundarySection
  (Frontier complexLens frontierBase lowerFrontier upperFrontier circleFrontier)
open ActualIntegerFramingObstruction (Punctured diskTrivialization phase)

/-- The unchanged edge lifts give a nonzero quotient section on the original
lens, read in the supplied literal free normal coordinates. -/
def nativeWhitneySignedFrontierLoopTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (hβ : ContMDiff IPlane JFour ∞ β)
    (B : SmoothNormalCoordinateData β hβ complexLens)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (lower : ∀ t : unitInterval, TangentSpace JFour (β (frontierBase (lowerFrontier t))))
    (upper : ∀ t : unitInterval, TangentSpace JFour (β (frontierBase (upperFrontier t)))),
    let L : unitInterval → TangentBundle JFour X :=
      fun t => ⟨β (frontierBase (lowerFrontier t)),lower t⟩
    let U : unitInterval → TangentBundle JFour X :=
      fun t => ⟨β (frontierBase (upperFrontier t)),upper t⟩
    Continuous L → Continuous U → L 0 = U 0 → L 1 = U 1 →
    (∀ t, (Submodule.Quotient.mk (lower t) :
      DiskNormalQuotient β (frontierBase (lowerFrontier t))) ≠ 0) →
    (∀ t, (Submodule.Quotient.mk (upper t) :
      DiskNormalQuotient β (frontierBase (upperFrontier t))) ≠ 0) →
    ∃ (v : ∀ p : Frontier, TangentSpace JFour (β (frontierBase p)))
      (c : C(Frontier,Punctured)) (loop : C(Circle,Punctured)) (unitLoop : C(Circle,Circle)),
      let Q : Frontier → NormalTotal β complexLens :=
        fun p => ⟨frontierBase p,Submodule.Quotient.mk (v p)⟩
      let τ := diskTrivialization B
      Continuous (fun p : Frontier => (⟨β (frontierBase p),v p⟩ : TangentBundle JFour X)) ∧
      Continuous Q ∧
      (∀ p : Frontier, (Submodule.Quotient.mk (v p) :
        DiskNormalQuotient β (frontierBase p)) ≠ 0) ∧
      (∀ t, v (lowerFrontier t) = lower t ∧ v (upperFrontier t) = upper t) ∧
      (∀ p, (c p).val = (τ (Q p)).2) ∧
      (∀ t, (c (lowerFrontier t)).val =
          (τ ⟨frontierBase (lowerFrontier t),Submodule.Quotient.mk (lower t)⟩).2 ∧
        (c (upperFrontier t)).val =
          (τ ⟨frontierBase (upperFrontier t),Submodule.Quotient.mk (upper t)⟩).2) ∧
      ∀ u, loop u = c (circleFrontier e he u) ∧ unitLoop u = phase (loop u)

end Poincare4D.ActualNativeWhitneySignedFrontierLoop
#print axioms Poincare4D.ActualNativeWhitneySignedFrontierLoop.nativeWhitneySignedFrontierLoopTarget
