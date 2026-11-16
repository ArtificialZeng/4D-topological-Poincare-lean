import H1I2CoreMap
import H1I2Prelim
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A closed noncompact component in C prevents the containing Y-component
from being compact, provided each Y-point can reach C. -/
theorem inv1_of_closed_reachable_subset {C Y : Set (W U)} (hC : IsClosed C)
    (hCY : C ⊆ Y) (hInv : Inv1 C)
    (hreach : ∀ y : Y, ∃ z : C, JoinedIn Y y.val z.val) : Inv1 Y := by
  intro y hy
  obtain ⟨z, hz⟩ := hreach y
  have hcompactY : IsCompact (connectedComponentIn Y y.val) := by
    rw [connectedComponentIn_eq_image y.property]
    exact hy.image continuous_subtype_val
  have hclosedC : IsClosed (connectedComponentIn C z.val) := by
    rw [connectedComponentIn_eq_image z.property]
    exact hC.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hzY : z.val ∈ connectedComponentIn Y y.val := by
    rw [connectedComponentIn_eq_image y.property]
    exact ⟨⟨z.val, hCY z.property⟩,
      pathComponent_subset_component y hz.joined_subtype, rfl⟩
  have hsub : connectedComponentIn C z.val ⊆ connectedComponentIn Y y.val := by
    rw [connectedComponentIn_eq hzY]
    exact connectedComponentIn_mono z.val hCY
  have hcompactC : IsCompact (connectedComponentIn C z.val) :=
    hcompactY.of_isClosed_subset hclosedC hsub
  apply hInv z
  rw [connectedComponentIn_eq_image z.property] at hcompactC
  exact Subtype.isCompact_iff.mpr hcompactC
end Poincare4D.H1.Handle.H1I2
