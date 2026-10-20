import ActualClosedTailCompactRegion
import RetainedClosedComponents

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.ActualClosedCompactComponentDeletion
open ProperCobordism OriginalCountableMorseDecomposition ActualRegularTailPush
  ActualClosedTailCompactRegion ActualClosedTailComponentBridge
  ActualImprovedCompactEndComponents

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U) (n : ℕ)

/-- Original-data retention topology. The actual same-R instant push and
native local connectedness are produced internally. No local connectedness
of the CLOSED tail, desired clopen locus, or collar is assumed. -/
theorem original_retention_topology :
    IsClosed (retainedSet R n) ∧
    frontier (retainedSet R n) ⊆ {x | R.function x=R.inputs.level n} ∧
    IsClopen ((Subtype.val : {x : CappedCylinder (U:Set P) //
      R.function x=R.inputs.level n} → CappedCylinder (U:Set P)) ⁻¹' retainedSet R n) := by
  let : LocallyConnectedSpace (CappedCylinder (U:Set P)) := actual_locallyConnectedSpace
  let A : Set (CappedCylinder (U:Set P)) := {x | R.inputs.level n≤R.function x}
  let B : Set (CappedCylinder (U:Set P)) := {x | R.inputs.level n<R.function x}
  have hA : IsClosed A := isClosed_le continuous_const R.data.smooth.continuous
  have hB : IsOpen B := isOpen_lt continuous_const R.data.smooth.continuous
  have hBA : B⊆A := by
    intro x hx
    change R.inputs.level n<R.function x at hx
    change R.inputs.level n≤R.function x
    exact hx.le
  obtain ⟨D⟩ := original_regular_tail_push R n
  have hc : IsClosed (retainedSet R n) :=
    RetainedClosedComponents.isClosed_retained hA hB hBA D.deformation D.zero D.positive
  have hfront := RetainedClosedComponents.frontier_retained_subset
    hA hB hBA D.deformation D.zero D.positive
  let F : C({x : CappedCylinder (U:Set P) // R.function x=R.inputs.level n}, A) := {
    toFun := fun x => ⟨x.val,x.property.ge⟩
    continuous_toFun := continuous_subtype_val.subtype_mk _ }
  have hlevel := RetainedClosedComponents.isClopen_retained_preimage
    hA hB hBA D.deformation D.zero D.positive F
  refine ⟨hc,?_,hlevel⟩
  intro x hx
  have hh := hfront hx
  exact le_antisymm (le_of_not_gt hh.2) hh.1

/-- Every surviving component is literally its original closed-tail component. -/
theorem retained_component_eq
    (x : CappedCylinder (U:Set P)) (hx : x∈retainedSet R n) :
    connectedComponentIn (retainedSet R n) x=
      connectedComponentIn {z | R.inputs.level n≤R.function z} x :=
  RetainedClosedComponents.component_after_retaining hx

/-- Noncompactness belongs to the actual surviving component itself. -/
theorem retained_component_noncompact
    (x : CappedCylinder (U:Set P)) (hx : x∈retainedSet R n) :
    ¬IsCompact (connectedComponentIn (retainedSet R n) x) := by
  rw [retained_component_eq R n x hx]
  exact hx.2

/-- BOTH actual original physical ends meet every surviving component;
no end witness or desired component relation is a final input. -/
theorem retained_component_meets_both_ends
    (x : CappedCylinder (U:Set P)) (hx : x∈retainedSet R n) :
    (∃p : P, bottom (U:Set P) p∈connectedComponentIn (retainedSet R n) x) ∧
    (∃q : U, top (U:Set P) q∈connectedComponentIn (retainedSet R n) x) := by
  rw [retained_component_eq R n x hx]
  exact original_noncompact_closed_tail_meets_both_ends R n x hx.1 hx.2

/-- The complete original-R compact-component deletion package on the SAME W.
This is the literal retained subset and its proven topology/compact-region
control, not a claimed smooth collared deletion or component injection. -/
theorem original_closed_compact_component_deletion :
    IsClosed (retainedSet R n) ∧ (retainedSet R n).Nonempty ∧
    IsCompact (closure ((retainedSet R n)ᶜ)) ∧
    (frontier (retainedSet R n) ⊆ {x | R.function x=R.inputs.level n}) ∧
    IsClopen ((Subtype.val : {x : CappedCylinder (U:Set P) //
      R.function x=R.inputs.level n} → CappedCylinder (U:Set P)) ⁻¹' retainedSet R n) ∧
    ∀x∈retainedSet R n,
      connectedComponentIn (retainedSet R n) x=
        connectedComponentIn {z | R.inputs.level n≤R.function z} x ∧
      ¬IsCompact (connectedComponentIn (retainedSet R n) x) ∧
      (∃p : P, bottom (U:Set P) p∈connectedComponentIn (retainedSet R n) x) ∧
      (∃q : U, top (U:Set P) q∈connectedComponentIn (retainedSet R n) x) := by
  obtain ⟨hc,hfront,hlevel⟩ := original_retention_topology R n
  refine ⟨hc,retainedSet_nonempty R n,isCompact_closure_retained_compl R n,
    hfront,hlevel,?_⟩
  intro x hx
  exact ⟨retained_component_eq R n x hx,retained_component_noncompact R n x hx,
    retained_component_meets_both_ends R n x hx⟩

end Poincare4D.ActualClosedCompactComponentDeletion
