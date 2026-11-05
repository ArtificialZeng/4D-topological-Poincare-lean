import SelectedSphereInteriorTarget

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

def jointSphereInteriorLiteralTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (cap : ℂ → X) (κ Rchart : ℝ) (β : Circle),
    0 < κ → κ < Rchart → NativeImmersedCap.annulus Rchart ⊆ c.source →
    (∀ z : ℂ, JFour.IsInteriorPoint (cap z)) →
    (∀ q : ℝ × ℂ, JFour.IsInteriorPoint (jointCap c cap κ β q)) ∧
    ∀ (θ ell : ℝ → ℝ) (p : CellBoundary 3),
      JFour.IsInteriorPoint (twoLiftCompressionMap c cap κ β θ ell p)

def selectedSphereInteriorLiteralTarget : Prop :=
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
        JFour.IsInteriorPoint (selectedSphere c G χ κ β δ a b v p)

theorem jointSphereInterior_exact :
    jointSphereInteriorTarget ↔ jointSphereInteriorLiteralTarget := Iff.rfl

theorem selectedSphereInterior_exact :
    selectedSphereInteriorTarget ↔ selectedSphereInteriorLiteralTarget := Iff.rfl

end Poincare4D.ActualSelectedSphereInterior

#print axioms Poincare4D.ActualSelectedSphereInterior.jointSphereInterior_exact
#print axioms Poincare4D.ActualSelectedSphereInterior.selectedSphereInterior_exact
