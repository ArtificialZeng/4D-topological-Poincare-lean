import NativeWhitneyTwistCommonSignTarget

noncomputable section
set_option autoImplicit false
open Set Function Bundle Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistCommonSign
open ActualBoundaryTwistStrip (Four)
open ManifoldRelativeImmersion (IPlane JFour)
open WholeWhitneyCollar (Lens BoundaryComparison)
open ActualWhitneyCircle (ClosedDisk)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel lowerTwistBaseline)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistClosedBox lowerTwistOriginalSource)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource lowerTwistFitAffine lowerTwistFitLinear)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk GlobalIntegerTwistData)
open ActualNativeWhitneyTwistRelativeCoordinates (lowerTwistRelativeExterior lowerTwistRelativePatchInterior)
open ActualNativeWhitneyTwistPatchTransition (nativeWhitneyTwistPatchTransitionTarget)
open ActualIntegerFrequencyTwistPatch (multiPatch)
open ActualIntegerFrequencyQuotient (multiReading)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualIntegerFramingObstruction (diskTrivialization)
open ActualFramingCoordinateNaturality (orientationSign)
open ClosedBoundaryTwistPatch (rectangle)

/-- Evaluate the literal old frame on the physical old axis, without identifying
fibres at different times. -/
theorem nativeWhitneyTwistOldAxisSign_exact :
    nativeWhitneyTwistOldAxisSignTarget ↔
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (hβ : ContMDiff IPlane JFour ∞ β)
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (B : SmoothNormalCoordinateData β hβ complexLens) (r : ℝ),
    0 < r → lowerTwistClosedBox r ⊆ Ψ.source →
    (∀ t ∈ closedBall (1/2 : ℝ) r, ∀ s ∈ closedBall (0 : ℝ) r,
      (lowerTwistOriginalSource (t,s) ∈ complexLens ↔ 0 ≤ s) ∧
      Ψ (lowerTwistBaseline t s) = β (lowerTwistOriginalSource (t,s))) →
    ∃ (z : ball (1/2 : ℝ) r → complexLens) (A : ball (1/2 : ℝ) r → ℂ ≃L[ℝ] ℂ),
      LowerTwistOldAxisRead β Ψ B r z A
 := Iff.rfl

/-- The same original protected chart and old coordinates fix one orientation
sign, including when two fitted scales have different physical left anchors. -/
theorem nativeWhitneyTwistCommonSign_exact :
    nativeWhitneyTwistCommonSignTarget ↔
  nativeWhitneyTwistPatchTransitionTarget →
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (hβ : ContMDiff IPlane JFour ∞ β)
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (B : SmoothNormalCoordinateData β hβ complexLens) (r : ℝ) (V sphereSheet forbidden : Set X)
    (χ : Lens ≃ₜ ClosedDisk),
    BoundaryComparison χ → 0 < r → lowerTwistClosedBox r ⊆ Ψ.source →
    (∀ t ∈ closedBall (1/2 : ℝ) r, ∀ s ∈ closedBall (0 : ℝ) r,
      (lowerTwistOriginalSource (t,s) ∈ complexLens ↔ 0 ≤ s) ∧
      Ψ (lowerTwistBaseline t s) = β (lowerTwistOriginalSource (t,s))) →
    ∃ (zOld : ball (1/2 : ℝ) r → complexLens) (A : ball (1/2 : ℝ) r → ℂ ≃L[ℝ] ℂ)
      (sign : ℤ),
      LowerTwistOldAxisRead β Ψ B r zOld A ∧ (sign = 1 ∨ sign = -1) ∧
      (∀ t, orientationSign (A t) = sign) ∧
      ∀ (δ : ℝ) (m : ℤ) (G : GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m),
        let β' := lowerTwistActualDisk β Ψ δ m
        ∃ (B' : SmoothNormalCoordinateData β' G.smooth complexLens)
          (z : rectangle → complexLens) (L : rectangle → ℂ ≃L[ℝ] ℂ)
          (t : ball (1/2 : ℝ) r),
          IsClosed (lowerTwistRelativeExterior δ) ∧
          (∀ x ∈ lowerTwistRelativeExterior δ, β' =ᶠ[𝓝 x] β) ∧
          (∀ (x : complexLens), x.val ∉ lowerTwistRelativePatchInterior δ →
            ∀ v : TangentSpace JFour (β x),
              (diskTrivialization B ⟨x,Submodule.Quotient.mk v⟩).2 =
              (diskTrivialization B' ⟨x,Submodule.Quotient.mk
                (tangentSpaceCast JFour (β x) (β' x) v)⟩).2) ∧
          (∀ q, (z q).val = lowerTwistFitSource δ q.val) ∧
          Continuous (fun p : rectangle × ℂ => L p.1 p.2) ∧
          Continuous (fun p : rectangle × ℂ => (L p.1).symm p.2) ∧
          (∀ (q : rectangle) (w : Four),
            let x := lowerTwistFitAffine δ (multiPatch m q.val)
            let v := tangentSpaceCast JFour (Ψ x) (β' (z q))
              (mfderiv LowerTwistModel JFour Ψ x ((δ • lowerTwistFitLinear) w))
            (diskTrivialization B' ⟨z q,Submodule.Quotient.mk v⟩).2 = L q (multiReading m q.val w)) ∧
          t.val = lowerTwistSignTime δ ∧ z lowerTwistSignAnchor = zOld t ∧
          (∀ w : ℂ, L lowerTwistSignAnchor w = δ • A t w) ∧
          ∀ q, orientationSign (L q) = sign
 := Iff.rfl

end Poincare4D.ActualNativeWhitneyTwistCommonSign
#print axioms Poincare4D.ActualNativeWhitneyTwistCommonSign.nativeWhitneyTwistOldAxisSign_exact
#print axioms Poincare4D.ActualNativeWhitneyTwistCommonSign.nativeWhitneyTwistCommonSign_exact
