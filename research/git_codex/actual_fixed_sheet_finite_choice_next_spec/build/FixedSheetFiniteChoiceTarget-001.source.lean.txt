import FixedSheetFiniteCoverTarget
import FixedSheetRankStep
import FiniteTransverseChoice

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetFiniteChoice
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover FiniteNativePatchFamily

/-- Actual finite choice in one fixed original master family. A common small
parameter ball is explicit here and supplied upstream by compact stability.
The initial compact residual may have no coincidences; no successful parameter
or transverse replacement on any new core is assumed. This intermediate choice
does not by itself give the original entire ProtectedGenericDisk or exclude
mixed triples. The second sheet g never moves. -/
def fixedSheetFiniteChoiceTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (n : ℕ) (d : ℂ → X) (g : CellBoundary 3 → X)
    (_hg : ContMDiff SphereModel JFour ∞ g)
    (S U : Set ℂ) (_hS : IsCompact S)
    (center : Fin n → MixedSpace)
    (data : ∀ i, FixedSheetCoverData d g U (center i))
    (η : ℝ) (_hη : 0<η)
    (R : Set MixedSpace) (_hR : IsCompact R)
    (_hinit : NativeMixedSurjectiveOn d g R),
    let e := fun i => (data i).chart
    let ρ := fun i => (data i).bump
    let f := masterFamily e ρ d
    (∀ v : Parameters n, ‖v‖<η → ContMDiff IPlane JFour ∞ (f v)) →
    (∀ v : Parameters n, ‖v‖<η → ∀ z∈S,
      Injective (mfderiv IPlane JFour (f v) z)) →
    (∀ v : Parameters n, ‖v‖<η → ∀ j,
      MapsTo (f v) (data j).sourceBuffer (e j).source) →
    ∃ v : Parameters n, ‖v‖<η ∧
      NativeMixedSurjectiveOn (f v) g (R ∪ ⋃ i, (data i).pairCore)

end Poincare4D.ActualFixedSheetFiniteChoice
