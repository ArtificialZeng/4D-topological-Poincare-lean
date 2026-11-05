import OriginalGroupLabelMain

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

/-- The actual marked chart and original cap cover every point of the joint cap
and of the unperturbed two-lift sphere. -/
def jointSphereInteriorTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (cap : ℂ → X) (κ Rchart : ℝ) (β : Circle),
    0 < κ → κ < Rchart → NativeImmersedCap.annulus Rchart ⊆ c.source →
    (∀ z : ℂ, JFour.IsInteriorPoint (cap z)) →
    (∀ q : ℝ × ℂ, JFour.IsInteriorPoint (jointCap c cap κ β q)) ∧
    ∀ (θ ell : ℝ → ℝ) (p : CellBoundary 3),
      JFour.IsInteriorPoint (twoLiftCompressionMap c cap κ β θ ell p)

/-- The same fixed selected family has interior image on a smaller parameter ball
inside any prescribed retained positive radius. -/
def selectedSphereInteriorTarget : Prop :=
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

end Poincare4D.ActualSelectedSphereInterior

#print axioms Poincare4D.ActualSelectedSphereInterior.jointSphereInteriorTarget
#print axioms Poincare4D.ActualSelectedSphereInterior.selectedSphereInteriorTarget
