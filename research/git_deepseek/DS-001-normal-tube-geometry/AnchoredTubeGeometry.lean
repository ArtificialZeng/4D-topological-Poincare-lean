import TubeAssembly

/-! # Anchored normal-tube geometry (DS-001, new scope)

The DS-001 consumer body is frozen at proof HEAD `e4c73edc`. This file starts the remaining
substantive geometry: the anchored chart-level producer that ties the closed normal tubes to
the ORIGINAL prescribed centers `p : ι → M`, normalized to the model center `(1, 0)` in their
own charts. It builds on `LashofTubeAssembly.FlatChartFamily` (imported from the receipt olean
`20261018T115428Z`).

This round: the anchored structure, the center-in-tube lemma and the center-in-disc lemma.
The interior statement (`p i ∈ interior (D i)`) and the relative tube-extension/gluing lemma
are the next steps and are NOT claimed here. -/

noncomputable section
open Set Topology
open scoped ContinuousMap

namespace LashofTubeAssembly

/-- **Anchored chart-level geometric output.**  The thin `FlatChartFamily` data plus the
original prescribed centers `p : ι → M`, each lying in its own chart domain and normalized to
the model center `(1, 0)` of that chart.  This is the normal form Codex's guidance asks for:
the derived disc of tube `i` then contains `p i`, so the tube family is tied to the original
bad set rather than to unrelated new discs. -/
structure AnchoredFlatChartFamily (M : Type*) [TopologicalSpace M] (k : ℕ) (ι : Type*)
    extends FlatChartFamily M k ι where
  /-- the original prescribed centers -/
  p : ι → M
  /-- each center lies in its own chart domain -/
  hpU : ∀ i, p i ∈ U i
  /-- the chart sends the center to the model center `(1, 0)` -/
  hcenter : ∀ i, φ i ⟨p i, hpU i⟩ = (1, 0)

namespace AnchoredFlatChartFamily

variable {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*}

/-- The consumer contract of the anchored family: the same `ChartFamilyData` bridge as the
unanchored structure (the anchoring only constrains the discs, it adds no consumer field). -/
noncomputable def toChartFamilyData (A : AnchoredFlatChartFamily M k ι) :
    ChartFamilyData M k ι :=
  A.toFlatChartFamily.toChartFamilyData

/-- The original center lies in its tube: the chart sends it to `(1, 0)` and the tube is
exactly the half-space preimage. -/
theorem center_mem_tube (A : AnchoredFlatChartFamily M k ι) (i : ι) : A.p i ∈ A.T i := by
  apply A.hcov i ⟨A.p i, A.hpU i⟩
  rw [A.hcenter i]
  exact show (0 : ℝ) ≤ ((1, 0) : ℝ × EuclideanSpace ℝ (Fin k)).1 by norm_num

/-- The original center lies in the derived disc (`(1, 0)` is the model center, inside the
closed model disc of radius `1/8`). -/
theorem center_mem_D (A : AnchoredFlatChartFamily M k ι) (i : ι) :
    A.p i ∈ A.toChartFamilyData.D i := by
  change ∃ hx : A.p i ∈ A.T i,
    ((halfspaceCoordinateOfChart (A.φ i) (A.hTU i) (A.hT i) (A.hcov i)) ⟨A.p i, hx⟩ :
      ℝ × EuclideanSpace ℝ (Fin k)) ∈ modelDisc k
  refine ⟨A.center_mem_tube i, ?_⟩
  have hcoord : ((halfspaceCoordinateOfChart (A.φ i) (A.hTU i) (A.hT i) (A.hcov i))
      ⟨A.p i, A.center_mem_tube i⟩ : ↥(HalfSpace k)) =
      ⟨((1, 0) : ℝ × EuclideanSpace ℝ (Fin k)), by
        show (0 : ℝ) ≤ ((1, 0) : ℝ × EuclideanSpace ℝ (Fin k)).1
        norm_num⟩ := by
    apply Subtype.ext
    rw [halfspaceCoordinateOfChart_apply]
    exact A.hcenter i
  rw [hcoord]
  show ((1 - 1) ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin k))‖ ^ 2 : ℝ) ≤ (1 / 8) ^ 2
  rw [norm_zero]
  norm_num

end AnchoredFlatChartFamily

end LashofTubeAssembly
