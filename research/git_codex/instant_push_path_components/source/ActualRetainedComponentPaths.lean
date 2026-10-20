import InstantPushPathComponents
import ActualClosedCompactComponentDeletion
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff

namespace Poincare4D.ActualRetainedComponentPaths
open ProperCobordism OriginalCountableMorseDecomposition ActualRegularTailPush
  ActualClosedTailCompactRegion ActualClosedTailComponentBridge
  ActualClosedCompactComponentDeletion ActualImprovedCompactEndComponents

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The original native W is locally path connected; this does not assert
that an arbitrary closed subset of W has that property. -/
theorem actual_locallyPathConnectedSpace :
    LocallyPathConnectedSpace (CappedCylinder (U:Set P)) := by
  let : LocallyPathConnectedSpace P := ChartedSpace.locallyPathConnectedSpace Euclidean4 P
  let : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  exact (CappedBoundary.cappedOpen U).isOpen.locallyPathConnectedSpace

/-- Every surviving actual closed-tail component admits actual connecting
paths, obtained from the original instant push and its open strict tail. -/
theorem original_retained_component_isPathConnected (R : OriginalRealization U) (n : ℕ)
    (x : CappedCylinder (U:Set P)) (hx : x∈retainedSet R n) :
    IsPathConnected (connectedComponentIn (retainedSet R n) x) := by
  let : LocallyPathConnectedSpace (CappedCylinder (U:Set P)) := actual_locallyPathConnectedSpace
  let A : Set (CappedCylinder (U:Set P)) := {z | R.inputs.level n≤R.function z}
  let B : Set (CappedCylinder (U:Set P)) := {z | R.inputs.level n<R.function z}
  have hB : IsOpen B := isOpen_lt continuous_const R.data.smooth.continuous
  let : LocallyPathConnectedSpace B := hB.locallyPathConnectedSpace
  have hBA : B⊆A := by
    intro z hz
    change R.inputs.level n<R.function z at hz
    change R.inputs.level n≤R.function z
    exact hz.le
  obtain ⟨D⟩ := original_regular_tail_push R n
  rw [retained_component_eq R n x hx]
  rw [connectedComponentIn_eq_image (F:=A) (x:=x) (show x∈A from hx.1)]
  exact (InstantPushPathComponents.isPathConnected_connectedComponent hBA
    D.deformation D.zero D.positive ⟨x,hx.1⟩).image continuous_subtype_val

/-- The continuous path remains in the SAME actual retained component. No
neat smooth embedding or handle-exchange conclusion is asserted. -/
theorem original_retained_component_joinedIn (R : OriginalRealization U) (n : ℕ)
    (x : CappedCylinder (U:Set P)) (hx : x∈retainedSet R n)
    (y : CappedCylinder (U:Set P))
    (hy : y∈connectedComponentIn (retainedSet R n) x) :
    JoinedIn (connectedComponentIn (retainedSet R n) x) x y :=
  (original_retained_component_isPathConnected R n x hx).joinedIn
    x (mem_connectedComponentIn hx) y hy

/-- The two ORIGINAL physical ends can be joined within each actual retained
component. This produces a path, not a framed or locally flat arc tube. -/
theorem original_retained_both_end_path (R : OriginalRealization U) (n : ℕ)
    (x : CappedCylinder (U:Set P)) (hx : x∈retainedSet R n) :
    ∃p:P, ∃q:U, JoinedIn (connectedComponentIn (retainedSet R n) x)
      (bottom (U:Set P) p) (top (U:Set P) q) := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := retained_component_meets_both_ends R n x hx
  exact ⟨p,q,(original_retained_component_isPathConnected R n x hx).joinedIn _ hp _ hq⟩

end Poincare4D.ActualRetainedComponentPaths
