import RoundExitRegularityMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualRoundExitRegularity
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualRoundMixedTransport ActualRoundLensSource
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The fixed lower exit is regular and has exactly its own whole-disk preimage
for the SAME original protected disk and the SAME actual round source. No clean
exit, embedded disk, or successful exception avoidance is an input. -/
theorem actual_fixed_round_exit_regularity :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s) (A : TubeArcData O T Q S a b)
    (C : WholeCollar O T Q S a b A) (F : C(Lens,X))
    (N : Set WholeWhitneyCollar.Plane) (B : ProtectedGenericDisk C F N)
    (α : ℂ → WholeWhitneyCollar.Plane),
    ContDiffOn ℝ ∞ α roundCornersᶜ →
    EqOn α roundLensFormula (closedBall (0:ℂ) 1) →
    (∀ z ∈ closedBall (0:ℂ) 1, z ∉ roundCorners → Injective (fderiv ℝ α z)) →
    let δ := roundDiskMap B.beta α
    (-Complex.I) ∈ sphere (0:ℂ) 1 ∧
    (-Complex.I) ∉ roundExceptionSet δ ∧
    Injective (mfderiv IPlane JFour δ (-Complex.I)) ∧
    ∀ w ∈ closedBall (0:ℂ) 1, δ w = δ (-Complex.I) → w = -Complex.I
 := roundExitRegularityTarget_holds

end Poincare4D.ActualRoundExitRegularity
