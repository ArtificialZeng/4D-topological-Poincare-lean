import NativeCompactDiskWorkingCore

/-! Specification only: a SINGLE genuine native working manifold contains
all original compact disk images and the unchanged original compact source.
No work region, metric, successful lift, clearing or BoundaryData is assumed.
Cross-disk equality is retained so the common finite-clearing hypotheses can
be transported without changing any original closed disk. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCommonClearedWhitneyFamilyNext
open NativeInteriorWorkingRegion

/-- Immediate unproved finite-family extension of the existing single-disk
work-region producer. This is a definition of the next contract, not its proof. -/
def commonNativeFamilyWorkingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (N : Type) [TopologicalSpace N] [CompactSpace N]
    (f : C(N, X)) (_hf : ∀ u, JFour.IsInteriorPoint (f u))
    (ι : Type) [Fintype ι]
    (δ : ι → ℂ → X) (_hδ : ∀ i, Continuous (δ i))
    (E : ι → Set ℂ) (_hE : ∀ i, (E i).Finite)
    (_hEsub : ∀ i, E i ⊆ closedBall (0 : ℂ) 1)
    (_hs : ∀ i, ContMDiffOn IPlane JFour ∞ (δ i) (E i)ᶜ)
    (_hint : ∀ i z, z ∈ closedBall (0 : ℂ) 1 → JFour.IsInteriorPoint (δ i z)),
    letI := nativeInteriorAtlas X
    letI := nativeInteriorIsManifold X
    ∃ V : Opens (nativeInteriorOpen X),
      SecondCountableTopology V ∧
      Nonempty (DifferentialGeometry.SmoothRiemannianMetric IFour V) ∧
      CompactlyCoherentSpace V ∧
      IsLocalDiffeomorph IFour JFour ∞ (fun v : V => v.val.val) ∧
      ∃ (δV : ι → C(ℂ, V)) (fV : C(N, V)),
        (∀ i, ContMDiffOn IPlane IFour ∞ (δV i) (E i)ᶜ) ∧
        (∀ u, (fV u).val.val = f u) ∧
        (∀ i, EqOn (fun z => (δV i z).val.val) (δ i) (closedBall (0 : ℂ) 1)) ∧
        (∀ i z, z ∈ closedBall (0 : ℂ) 1 →
          (fun w => (δV i w).val.val) =ᶠ[𝓝 z] δ i) ∧
        (∀ i z, z ∈ closedBall (0 : ℂ) 1 → z ∉ E i →
          (Injective (mfderiv IPlane IFour (δV i) z) ↔
            Injective (mfderiv IPlane JFour (δ i) z))) ∧
        (∀ i j z, z ∈ closedBall (0 : ℂ) 1 →
          ∀ w, w ∈ closedBall (0 : ℂ) 1 →
            (δV i z = δV j w ↔ δ i z = δ j w))

#print axioms commonNativeFamilyWorkingTarget
end Poincare4D.ActualCommonClearedWhitneyFamilyNext
