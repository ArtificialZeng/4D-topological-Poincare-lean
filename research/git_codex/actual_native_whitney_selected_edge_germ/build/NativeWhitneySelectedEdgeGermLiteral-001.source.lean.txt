import NativeWhitneySelectedEdgeGermTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualNativeWhitneySelectedEdgeGerm
open WholeWhitneyCollar (Plane lens diam upper planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyCollarPaste (nativeEdgePatch)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart)
open ActualNativeWhitneyOriginalPairCollarJets (OriginalPairEdgeJetRead originalJetLower originalJetUpper)

theorem nativeWhitneySelectedEdgeGerm_literal : nativeWhitneySelectedEdgeGermTarget ↔
  (∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (H H₀ H₁ P : Plane → X) (O : Set Plane)
    (diskSide : Bool) (η δ : ℝ)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (sheet : Set X) (γ ν : ℝ → ℂ),
    ContMDiff IPlane JFour ∞ β →
    IsOpen O → frontier lens ⊆ O → EqOn (β ∘ planeCoordinates.symm) H O →
    0 < η → 0 < δ →
    EqOn H (P ∘ seamEdgeChart diskSide) (nativeEdgePatch diskSide η δ) →
    OriginalPairEdgeJetRead Φ sheet diskSide H₀ H₁ P γ ν η δ →
    ∀ t ∈ Ioo (originalJetLower η) (originalJetUpper η),
      let z : Plane := (t,0)
      let F : Plane → ℂ := planeCoordinates.symm ∘ seamEdgeChart diskSide
      (β ∘ F) =ᶠ[𝓝 z] P ∧
      β (F z) = P z ∧ β (F z) ∈ Φ.target ∧ β (F z) ∈ sheet ∧
      (mfderiv IPlane JFour β (F z)).range = (mfderiv planeModel JFour P z).range ∧
      Φ.symm (β (F z)) = (γ t,0) ∧
      (fderiv ℝ (fun q : Plane => Φ.symm (β (F q))) z (0,1)).2 = ν t) := Iff.rfl

end Poincare4D.ActualNativeWhitneySelectedEdgeGerm
#print axioms Poincare4D.ActualNativeWhitneySelectedEdgeGerm.nativeWhitneySelectedEdgeGerm_literal
