import NativeWhitneyLowerLiftContinuityTarget

noncomputable section
set_option autoImplicit false
open Set Function Bundle Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyLowerLiftContinuity
open WholeWhitneyCollar (Plane planeModel lens)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNormalQuotientBundle (NormalTotal)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart)
open ActualNativeWhitneyCompleteEdgeStrip (EdgeRegularOn)
open ActualNativeWhitneyOriginalPairCollarJets
  (OriginalPairEdgeJetRead originalJetLower originalJetUpper)
open ActualNativeWhitneyOriginalPairEdgeClasses (CleanOriginalEdgeClasses)

theorem nativeWhitneyMiddleLowerLiftContinuity_literal : nativeWhitneyMiddleLowerLiftContinuityTarget ↔ (
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (S : CellBoundary 3 → X) (Γ : ℝ → CellBoundary 3)
    (e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (H₀ H₁ P : Plane → X) (ν : ℝ → ℂ) (W : Set ℂ) (U : Set X) (ρ l u η δ : ℝ),
    ContMDiff SphereModel JFour ∞ S → (∀ z, Injective (mfderiv SphereModel JFour S z)) →
    e.source = {Γ 0}ᶜ → Injective Γ → Ioo l u ⊆ Ioo (0 : ℝ) 1 →
    0 < η → 0 < δ → l < η/4 → 1-η/4 < u →
    let γ := e ∘ Γ
    nativeMiddleArcChartProperty Φ W U (range S) ρ l u (S ∘ e.symm) γ (S ∘ Γ) →
    EdgeRegularOn P (S ∘ Γ) (η/2) (1-η/2) δ →
    OriginalPairEdgeJetRead Φ (range S) false H₀ H₁ P γ ν η δ →
    CleanOriginalEdgeClasses β P false η Φ (range S) (S ∘ e.symm) γ ν →
    let J := Ioo (originalJetLower η) (originalJetUpper η)
    let F : Plane → ℂ := planeCoordinates.symm ∘ seamEdgeChart false
    let T : Set ℂ := planeCoordinates ⁻¹' lens
    let v : ∀ t : ℝ, TangentSpace JFour (β (F (t,0))) := fun t =>
      mfderiv TubeModel JFour Φ (γ t,0) (Complex.I * fderiv ℝ γ t (1 : ℝ),0)
    ContinuousOn (fun t : ℝ => (⟨β (F (t,0)),v t⟩ : TangentBundle JFour X)) J ∧
    (∀ t ∈ J,
      let B := (mfderiv IPlane JFour β (F (t,0))).range
      let L := (mfderiv SphereModel JFour S (Γ t)).range
      let D := mfderiv planeModel JFour P (t,0)
      β (F (t,0)) = P (t,0) ∧ β (F (t,0)) = S (Γ t) ∧ B = D.range ∧ v t ∈ L ∧
      mfderiv JFour TubeModel Φ.symm (β (F (t,0))) (v t) =
        (Complex.I * fderiv ℝ γ t (1 : ℝ),0) ∧
      B ⊓ L = ℝ ∙ (D (1,0)) ∧ Module.finrank ℝ (L.map B.mkQ) = 1 ∧ B.mkQ (v t) ≠ 0) ∧
    ∃ hBase : MapsTo (fun t : ℝ => F (t,0)) J T,
      let b : J → T := fun t => ⟨F (t.val,0),hBase t.property⟩
      Continuous (fun t : J => (⟨b t,Submodule.Quotient.mk (v t.val)⟩ : NormalTotal β T))) := Iff.rfl

end Poincare4D.ActualNativeWhitneyLowerLiftContinuity
#print axioms Poincare4D.ActualNativeWhitneyLowerLiftContinuity.nativeWhitneyMiddleLowerLiftContinuity_literal
