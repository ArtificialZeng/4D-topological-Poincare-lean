import CofinalFiniteAugmentation
import Mathlib.Topology.Compactness.LocallyFinite

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCountableHalfhandleLocalFiniteness
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualCofinalFiniteAugmentation OriginalFinitePi0Augmentation
  ActualWholeCalibratedHalfhandle

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} (F : CofinalFamily R)

/-- Every saved bottom piece of every saved original endpoint pair at stage n. -/
abbrev BottomIndex (n : ℕ) :=
  Σ i : Fin (F.stage n).bottom_endpoints.count,
    Fin ((F.stage n).bottom_geometry.C.pieces i).count

/-- The corresponding U-valued top pieces, with their unchanged saved labels. -/
abbrev TopIndex (n : ℕ) :=
  Σ i : Fin (F.stage n).top_endpoints.count,
    Fin ((F.stage n).top_geometry.C.pieces i).count

abbrev StageIndex (n : ℕ) := Sum (BottomIndex F n) (TopIndex F n)

/-- The genuine countable index of ALL saved whole branches. Empty stages are allowed. -/
abbrev BranchIndex := Σ n : ℕ, StageIndex F n

theorem branchIndex_countable : Countable (BranchIndex F) := by
  infer_instance

/-- Literal actual whole images of the SAME saved G maps. No new family is chosen. -/
def wholeImage : BranchIndex F → Set (CappedCylinder (U:Set P))
  | ⟨n,Sum.inl i⟩ => range ((F.stage n).bottom_geometry.G i).calibrated.map
  | ⟨n,Sum.inr j⟩ => range ((F.stage n).top_geometry.G j).calibrated.map

@[simp] theorem wholeImage_bottom (n : ℕ) (i : BottomIndex F n) :
    wholeImage F ⟨n,Sum.inl i⟩ =
      range ((F.stage n).bottom_geometry.G i).calibrated.map := rfl

@[simp] theorem wholeImage_top (n : ℕ) (i : TopIndex F n) :
    wholeImage F ⟨n,Sum.inr i⟩ =
      range ((F.stage n).top_geometry.G i).calibrated.map := rfl

/-- Every full closed whole branch image is compact, including all normals and roof. -/
theorem wholeImage_compact (b : BranchIndex F) : IsCompact (wholeImage F b) := by
  rcases b with ⟨n,s⟩
  cases s with
  | inl i => exact isCompact_range ((F.stage n).bottom_geometry.G i).calibrated.closed_embedding.continuous
  | inr i => exact isCompact_range ((F.stage n).top_geometry.G i).calibrated.closed_embedding.continuous

/-- Every saved image lies in its OWN same literal finite augmentation. -/
theorem wholeImage_subset_tail (b : BranchIndex F) : wholeImage F b ⊆ F.tail b.1 := by
  rcases b with ⟨n,s⟩
  cases s with
  | inl i =>
    exact ActualWholeHalfhandleTailAdjunction.bottom_range_subset_Aplus R (F.k n)
      (fun x => ((F.stage n).bottom_geometry.G x).calibrated)
      (fun x => ((F.stage n).top_geometry.G x).calibrated) i
  | inr i =>
    exact ActualWholeHalfhandleTailAdjunction.top_range_subset_Aplus R (F.k n)
      (fun x => ((F.stage n).bottom_geometry.G x).calibrated)
      (fun x => ((F.stage n).top_geometry.G x).calibrated) i

end Poincare4D.ActualCountableHalfhandleLocalFiniteness
