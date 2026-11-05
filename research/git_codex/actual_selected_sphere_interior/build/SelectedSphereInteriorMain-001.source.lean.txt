import SelectedSphereInteriorCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSelectedSphereInterior

open Set Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (ICoord JFour)
open ActualOriginalSameCapBoundaryFrame (disk)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualIncomingJointCollar ActualPhaseLiftCompression
open ActualOriginalExpandedSphereLedgerApplication (fixedSelectedSphereProperty)
open ActualMaskedCapSphereFeet (selectedSphere)

theorem actual_joint_sphere_interior : jointSphereInteriorTarget :=
  jointSphereInteriorTarget_holds

theorem actual_selected_sphere_interior : selectedSphereInteriorTarget :=
  selectedSphereInteriorTarget_holds

theorem actual_joint_sphere_interior_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (cap : ℂ → X) (κ Rchart : ℝ) (β : Circle),
    0 < κ → κ < Rchart → NativeImmersedCap.annulus Rchart ⊆ c.source →
    (∀ z : ℂ, JFour.IsInteriorPoint (cap z)) →
    (∀ q : ℝ × ℂ, JFour.IsInteriorPoint (jointCap c cap κ β q)) ∧
    ∀ (θ ell : ℝ → ℝ) (p : CellBoundary 3),
      JFour.IsInteriorPoint (twoLiftCompressionMap c cap κ β θ ell p) :=
  jointSphereInterior_exact.mp actual_joint_sphere_interior

theorem actual_selected_sphere_interior_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (P : IsolatedDoublePointPacket cap disk)
    (G : CompatiblePlumbingData cap disk P) (χ : ℂ → ℝ)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (κ Rchart : ℝ) (β : Circle) (δ η a b etaSign : ℝ),
    0 < κ → κ < Rchart → NativeImmersedCap.annulus Rchart ⊆ c.source →
    (∀ z : ℂ, JFour.IsInteriorPoint (cap z)) →
    fixedSelectedSphereProperty cap P G χ c κ β δ η a b →
    0 < etaSign → etaSign < η →
    ∃ ν : ℝ, 0 < ν ∧ ν < etaSign ∧
      ∀ v ∈ ball (0 : ℂ) ν, ∀ p : CellBoundary 3,
        JFour.IsInteriorPoint (selectedSphere c G χ κ β δ a b v p) :=
  selectedSphereInterior_exact.mp actual_selected_sphere_interior

end Poincare4D.ActualSelectedSphereInterior

#print axioms Poincare4D.ActualSelectedSphereInterior.actual_joint_sphere_interior
#print axioms Poincare4D.ActualSelectedSphereInterior.actual_selected_sphere_interior
#print axioms Poincare4D.ActualSelectedSphereInterior.actual_joint_sphere_interior_literal
#print axioms Poincare4D.ActualSelectedSphereInterior.actual_selected_sphere_interior_literal
