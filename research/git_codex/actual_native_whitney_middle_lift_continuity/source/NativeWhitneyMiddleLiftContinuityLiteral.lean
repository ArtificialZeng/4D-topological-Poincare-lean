import NativeWhitneyMiddleLiftContinuityTarget

noncomputable section
set_option autoImplicit false
open Set Function Bundle Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyMiddleLiftContinuity
open WholeWhitneyCollar (Plane lens)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNormalQuotientBundle (NormalTotal)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart)
open ActualNativeWhitneyOriginalPairCollarJets
  (OriginalPairEdgeJetRead originalJetLower originalJetUpper)
open ActualNativeWhitneyOriginalPairEdgeClasses (CleanOriginalEdgeClasses)

theorem nativeWhitneyMiddleUpperLiftContinuity_literal : nativeWhitneyMiddleUpperLiftContinuityTarget ↔ (
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β g : ℂ → X) (R : ℝ) (H₀ H₁ Q : Plane → X) (Δ ν : ℝ → ℂ)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (W : Set ℂ) (U : Set X) (ρ l u η δ : ℝ),
    0 < η → l < η/4 → 1-η/4 < u → Ioo l u ⊆ Ioo (0 : ℝ) 1 →
    nativeMiddleArcChartProperty Φ W U (g '' closedBall (0 : ℂ) R) ρ l u g Δ (g ∘ Δ) →
    OriginalPairEdgeJetRead Φ (g '' closedBall (0 : ℂ) R) true H₀ H₁ Q Δ ν η δ →
    CleanOriginalEdgeClasses β Q true η Φ (g '' closedBall (0 : ℂ) R) g Δ ν →
    let J := Ioo (originalJetLower η) (originalJetUpper η)
    let F : Plane → ℂ := planeCoordinates.symm ∘ seamEdgeChart true
    let T : Set ℂ := planeCoordinates ⁻¹' lens
    let v : ∀ t : ℝ, TangentSpace JFour (β (F (t,0))) := fun t =>
      mfderiv TubeModel JFour Φ (Δ t,0) (0,Complex.I * ν t)
    ContinuousOn (fun t : ℝ => (⟨β (F (t,0)),v t⟩ : TangentBundle JFour X)) J ∧
    (∀ t ∈ J,
      let B := (mfderiv IPlane JFour β (F (t,0))).range
      let L := (mfderiv IPlane JFour g (Δ t)).range
      β (F (t,0)) = Q (t,0) ∧ β (F (t,0)) = Φ (Δ t,0) ∧
      B.mkQ (v t) ∉ L.map B.mkQ) ∧
    ∃ hBase : MapsTo (fun t : ℝ => F (t,0)) J T,
      let b : J → T := fun t => ⟨F (t.val,0),hBase t.property⟩
      Continuous (fun t : J => (⟨b t,Submodule.Quotient.mk (v t.val)⟩ : NormalTotal β T))) := Iff.rfl

end Poincare4D.ActualNativeWhitneyMiddleLiftContinuity
#print axioms Poincare4D.ActualNativeWhitneyMiddleLiftContinuity.nativeWhitneyMiddleUpperLiftContinuity_literal
