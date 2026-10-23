import OriginalWholeBoundaryChartMain

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeWholeBoundaryChart
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open WholeWhitneyCollar ActualMatchedWhitneyCollar SameRichCollarGenericDisk
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem actual_compact_boundary_chart
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S) [ContractibleSpace S]
    (himm : ∀ z ∈ S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z ∈ S, JFour.IsInteriorPoint (d z))
    (Γ : Set ℂ) (hΓ : IsCompact Γ) (hne : Γ.Nonempty) (hΓS : Γ ⊆ S)
    (hinj : InjOn d Γ) :
    ∃ Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour (ℂ × ℂ) X ∞,
      Γ ×ˢ ({0} : Set ℂ) ⊆ Φ.source ∧
      (∀ z ∈ S, Φ (z,0) = d z) ∧
      ∀ V : Set X, IsOpen V → d '' Γ ⊆ V →
        ∃ U : Set ℂ, IsOpen U ∧ Γ ⊆ U ∧
          ∃ r : ℝ, 0 < r ∧ U ×ˢ ball (0 : ℂ) r ⊆ Φ.source ∧
            MapsTo Φ (U ×ˢ ball (0 : ℂ) r) V ∧
            ∀ z ∈ U, Φ (z,0) = d z :=
  compactBoundaryChartTarget_holds X d hd S hS himm hint Γ hΓ hne hΓS hinj

theorem actual_original_whole_boundary_chart
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b)
    (C : WholeCollar O T Q S a b A) (F : C(Lens,X))
    (N : Set WholeWhitneyCollar.Plane) (B : ProtectedGenericDisk C F N) :
    ∃ Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour (ℂ × ℂ) X ∞,
      (planeCoordinates ⁻¹' frontier lens) ×ˢ ({0} : Set ℂ) ⊆ Φ.source ∧
      (∀ z ∈ planeCoordinates ⁻¹' lens, Φ (z,0) = B.beta z) ∧
      ∀ V : Set X, IsOpen V → B.beta '' (planeCoordinates ⁻¹' frontier lens) ⊆ V →
        ∃ U : Set ℂ, IsOpen U ∧ (planeCoordinates ⁻¹' frontier lens) ⊆ U ∧
          ∃ r : ℝ, 0 < r ∧ U ×ˢ ball (0 : ℂ) r ⊆ Φ.source ∧
            MapsTo Φ (U ×ˢ ball (0 : ℂ) r) V ∧
            ∀ z ∈ U, Φ (z,0) = B.beta z :=
  originalWholeBoundaryChartTarget_holds X r s O T Q S a b A C F N B

#print axioms actual_compact_boundary_chart
#print axioms actual_original_whole_boundary_chart
end Poincare4D.ActualNativeWholeBoundaryChart
