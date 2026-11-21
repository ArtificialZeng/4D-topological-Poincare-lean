import I3UCutChecks
import Mathlib.Topology.Connected.Clopen

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def cutContour {X : Set (W U)} {N : NeatFrontier U X} {f : Disk 2 → W U}
    (C : InteriorCutCircle N f) : Set (Disk 2) :=
  {z | z ∈ C.window ∧ N.ρ (f z) = N.c}

theorem cut_contour_subset_level {X : Set (W U)} {N : NeatFrontier U X} {f : Disk 2 → W U}
    (C : InteriorCutCircle N f) : cutContour C ⊆ diskFrontierPreimage N f :=
  fun _ hz => ⟨ball_subset_closedBall (C.window_in_disk hz.1),hz.2⟩

/-- The compact isolated level selected by the cut is an entire connected
component of the preimage, even if the rest of the disk meets the frontier. -/
theorem cut_contour_is_component {X : Set (W U)} {N : NeatFrontier U X} {f : Disk 2 → W U}
    (C : InteriorCutCircle N f) {p : Disk 2} (hp : p ∈ cutContour C) :
    connectedComponentIn (diskFrontierPreimage N f) p = cutContour C := by
  let Z := diskFrontierPreimage N f
  have hZ : p ∈ Z := cut_contour_subset_level C hp
  let D := (Subtype.val : Z → Disk 2) ⁻¹' cutContour C
  have hD : D = (Subtype.val : Z → Disk 2) ⁻¹' C.window := by
    ext z
    change (z.val ∈ C.window ∧ N.ρ (f z.val) = N.c) ↔ z.val ∈ C.window
    have hz : N.ρ (f z.val) = N.c := z.property.2
    simp [hz]
  have hCl : IsClopen D := ⟨C.compact_level.isClosed.preimage continuous_subtype_val,
    hD ▸ (C.open_window.preimage continuous_subtype_val)⟩
  apply Subset.antisymm
  · rw [connectedComponentIn_eq_image hZ]
    rintro _ ⟨y,hy,rfl⟩
    exact hCl.connectedComponent_subset (show (⟨p,hZ⟩ : Z) ∈ D from hp) hy
  · exact C.connected_level.2.subset_connectedComponentIn hp (cut_contour_subset_level C)

/-- Removing a whole connected component preserves every other component
as a literal subset, regardless of whether the corresponding retained disk
region is connected. -/
theorem component_preserved_by_delete {A : Type*} [TopologicalSpace A] {Z : Set A}
    {p x : A} (hx : x ∈ Z \ connectedComponentIn Z p) :
    connectedComponentIn (Z \ connectedComponentIn Z p) x = connectedComponentIn Z x := by
  apply Subset.antisymm (connectedComponentIn_mono x diff_subset)
  apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx.1)
  intro y hy
  refine ⟨connectedComponentIn_subset _ _ hy,?_⟩
  intro hp
  have he := connectedComponentIn_eq hy
  have hep := connectedComponentIn_eq hp
  exact hx.2 ((he.trans hep.symm) ▸ mem_connectedComponentIn hx.1)

end Poincare4D.H1.Handle.I3U
