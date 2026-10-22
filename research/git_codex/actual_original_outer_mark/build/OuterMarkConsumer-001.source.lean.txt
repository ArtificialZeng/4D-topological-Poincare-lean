import OuterMark

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualOriginalOuterMark
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation ActualPlumbingCollisionClassification
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
open ActualWholeWhitneyBoundarySection CollarFillingInsertion ActualOriginalLensRoundRooms

theorem originalOuterMark_expanded :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (P : IsolatedDoublePointPacket d complexLens)
    (G : CompatiblePlumbingData d complexLens P)
    (n : ℕ) (a r : ℝ) (ha : CutRadius G a)
    (h : complexLens ≃ₜ closedBall (0:ℂ) (FiniteKinkPorts.outerRadius n)),
    (∀ t : unitInterval, (h (sourceLensHomeo.symm (lensDiam t))).val =
      (FiniteKinkPorts.outerRadius n) • (semicirclePoint t true).val) →
    (∀ t : unitInterval, (h (sourceLensHomeo.symm (lensUpper t))).val =
      (FiniteKinkPorts.outerRadius n) • (semicirclePoint t false).val) →
    ∀ (e : Lens ≃ₜ ClosedDisk), BoundaryComparison e →
    ∀ (χ : ℂ ≃ₜ ℂ)
      (hB : χ '' closedBall (0:ℂ) (r/2) = closedBall 0 GlobalSelfPlumbing.normalRadius)
      (O : Outside G a r ≃ₜ FiniteKinkPorts.Outside n),
    (∀ p, (O p).1.val = (h p.1.val).val ∧ (O p).2.val = χ p.2.val) →
    ∀ (θ : Circle) (w : closedBall (0:ℂ) (r/2)),
      ∃ hp : (boundaryParameter e θ w).val.1 ∈ frontier complexLens,
        O (originalBoundaryOutside G ha (boundaryParameter e θ w) hp) =
          FiniteKinkPorts.outerMark (standardOuter n χ hB θ w) := originalOuterMarkTarget_holds

#print axioms originalOuterMark_expanded
end Poincare4D.ActualOriginalOuterMark
