import OriginalActualFrontierFinite
import ClosedComponentFrontier
import FiniteClosedComponents

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.ActualRetainedTailFiniteComponents
open ProperCobordism OriginalCountableMorseDecomposition ActualRegularTailPush
  ActualClosedTailCompactRegion ActualClosedCompactComponentDeletion
  ActualImprovedCompactEndComponents

private theorem intrinsic_component_eq_preimage
    {X : Type*} [TopologicalSpace X] {S : Set X} (x : S) :
    connectedComponent x = (Subtype.val : S → X) ⁻¹'
      connectedComponentIn S (x : X) := by
  rw [connectedComponentIn_eq_image x.property]
  exact (Set.preimage_image_eq _ Subtype.val_injective).symm

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U) (n : ℕ)

/-- Every intrinsic component of the SAME original retained tail is clopen.
This follows from the actual instant push and equality with the original
closed-tail component, without asserting local connectedness of a closed subset. -/
theorem original_retained_component_isClopen (x : retainedSet R n) :
    IsClopen (connectedComponent x) := by
  let : LocallyConnectedSpace (CappedCylinder (U:Set P)) := actual_locallyConnectedSpace
  let A : Set (CappedCylinder (U:Set P)) := {z | R.inputs.level n ≤ R.function z}
  let B : Set (CappedCylinder (U:Set P)) := {z | R.inputs.level n < R.function z}
  have hA : IsClosed A := isClosed_le continuous_const R.data.smooth.continuous
  have hB : IsOpen B := isOpen_lt continuous_const R.data.smooth.continuous
  have hBA : B ⊆ A := fun _ hz => (show R.inputs.level n < R.function _ from hz).le
  obtain ⟨D⟩ := original_regular_tail_push R n
  let inclusion : retainedSet R n → A := fun y => ⟨y.val, y.property.1⟩
  have hi : Continuous inclusion := continuous_subtype_val.subtype_mk _
  have hc := InstantPushClopenLocus.isClopen_component_of_instant_push
    hA hB hBA D.deformation D.zero D.positive (inclusion x)
  have heq : connectedComponent x =
      inclusion ⁻¹' connectedComponent (inclusion x) := by
    rw [intrinsic_component_eq_preimage x,
      intrinsic_component_eq_preimage (inclusion x)]
    change (Subtype.val : retainedSet R n → CappedCylinder (U:Set P)) ⁻¹'
      connectedComponentIn (retainedSet R n) x.val =
      (Subtype.val : retainedSet R n → CappedCylinder (U:Set P)) ⁻¹'
        connectedComponentIn A x.val
    rw [retained_component_eq R n x.val x.property]
  rw [heq]
  exact hc.preimage hi

/-- If the SAME original retained tail is proper, each of its actual ambient
components meets its literal ambient frontier. The openness premise in DS121
is supplied by the preceding original-data producer. -/
theorem original_retained_component_meets_frontier
    (hproper : retainedSet R n ≠ Set.univ) (x : retainedSet R n) :
    (connectedComponentIn (retainedSet R n) (x : CappedCylinder (U:Set P)) ∩
      frontier (retainedSet R n)).Nonempty := by
  let : ConnectedSpace (CappedCylinder (U:Set P)) := original_connectedSpace R
  exact ClosedComponentFrontier.closed_component_meets_frontier
    (original_retention_topology R n).1 hproper
    (original_retained_component_isClopen R n x).2

/-- The SAME original retained closed tail has finitely many actual connected
components. In the proper case DS122 uses the literal frontier finiteness from
DS120 and the proved intrinsic openness; in the whole-space case the actual
ambient connectedness supplies a single component. No finiteness or local
connectedness certificate for the retained closed subset is a final input. -/
theorem original_retained_finite_components :
    Finite (ConnectedComponents (retainedSet R n)) := by
  let : ConnectedSpace (CappedCylinder (U:Set P)) := original_connectedSpace R
  by_cases hwhole : retainedSet R n = Set.univ
  · rw [hwhole]
    let : ConnectedSpace (Set.univ : Set (CappedCylinder (U:Set P))) :=
      isConnected_iff_connectedSpace.mp isConnected_univ
    infer_instance
  · let : Finite (ConnectedComponents (frontier (retainedSet R n))) :=
      OriginalActualFrontierFinite.original_actual_frontier_finite_components R n
    exact FiniteClosedComponents.finite_connectedComponents
      (original_retention_topology R n).1 hwhole
      (fun x => (original_retained_component_isClopen R n x).2)

end Poincare4D.ActualRetainedTailFiniteComponents
