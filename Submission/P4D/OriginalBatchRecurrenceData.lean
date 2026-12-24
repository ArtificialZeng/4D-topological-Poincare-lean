import Submission.P4D.Port436
import Submission.P4D.ActualPerforatedCompactExtension
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Original, unnormalized top-cell charts for the next annular-buffer step.
These charts are definitionally the existing cell charts followed by the actual
outer chart. No hole or radius is reselected. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Pointwise
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection EdwardsKirbyDerivedHandlePair LashofOrderedManifoldCells
open LashofFiniteOriginalShellAssembly
open LashofActualPerforatedCompactExtension
open DS057OriginalPerforatedCarrier (TopFaces)
namespace LashofOriginalBatchRecurrenceData

variable {M : Type} [TopologicalSpace M]
  {χ : OpenPartialHomeomorph Euclidean4 M} {D K : Set M} {B C : Set Euclidean4}

/-- The original full-cell chart, before the normalization by one quarter. -/
def originalCharts (g : BufferedShellData χ D K B C)
    (s : TopFaces g.S g.L) : OpenPartialHomeomorph Euclidean4 M :=
  (g.charts s).trans χ

/-- The actual original open holes at the unchanged radius one quarter. -/
def originalOpenHoles (g : BufferedShellData χ D K B C) : Set M :=
  ⋃ s, originalCharts g s '' ball 0 (1/4 : ℝ)

theorem originalCharts_apply (g : BufferedShellData χ D K B C)
    (s : TopFaces g.S g.L) (x : Euclidean4) :
    originalCharts g s x = χ (g.charts s x) := rfl

theorem originalCharts_image (g : BufferedShellData χ D K B C)
    (s : TopFaces g.S g.L) (X : Set Euclidean4) :
    originalCharts g s '' X = χ '' (g.charts s '' X) := by
  rw [originalCharts, OpenPartialHomeomorph.coe_trans, Set.image_comp]

theorem originalCharts_source_unit (g : BufferedShellData χ D K B C)
    (s : TopFaces g.S g.L) :
    closedBall (0 : Euclidean4) 1 ⊆ (originalCharts g s).source := by
  intro x hx
  rw [originalCharts, OpenPartialHomeomorph.trans_source, (g.chartData s).1]
  refine ⟨mem_univ x, ?_⟩
  apply (g.selected s.val s.property.1).1.trans inter_subset_left
  change g.charts s x ∈ (derivedNeighborhoodCell g.R s.val).space
  rw [← (g.chartData s).2.1]
  exact mem_image_of_mem _ hx

theorem originalCharts_unit_image (g : BufferedShellData χ D K B C)
    (s : TopFaces g.S g.L) :
    originalCharts g s '' closedBall 0 1 = χ '' cell g.R s.val := by
  rw [originalCharts_image, (g.chartData s).2.1]
  rfl

theorem originalCharts_closed_hole (g : BufferedShellData χ D K B C)
    (d : OriginalHoleFamily g) (s : TopFaces g.S g.L) :
    originalCharts g s '' closedBall 0 (1/4 : ℝ) = d.charts s '' closedBall 0 1 := by
  rw [originalCharts_image, d.same1]

theorem originalCharts_doubled_hole (g : BufferedShellData χ D K B C)
    (d : OriginalHoleFamily g) (s : TopFaces g.S g.L) :
    originalCharts g s '' closedBall 0 (1/2 : ℝ) = d.charts s '' closedBall 0 2 := by
  rw [originalCharts_image, d.same2]

/-- The equality also holds for the OPEN holes, not only their closed carriers. -/
theorem originalCharts_open_hole (g : BufferedShellData χ D K B C)
    (d : OriginalHoleFamily g) (s : TopFaces g.S g.L) :
    originalCharts g s '' ball 0 (1/4 : ℝ) = d.charts s '' ball 0 1 := by
  have hd : (d.charts s : Euclidean4 → M) =
      (originalCharts g s : Euclidean4 → M) ∘ (fun x => (1/4 : ℝ) • x) := by
    funext x
    exact d.formula s x
  rw [hd, Set.image_comp, image_smul, smul_unitBall_of_pos (by norm_num : (0:ℝ) < 1/4)]

theorem originalCharts_shell_eq (g : BufferedShellData χ D K B C)
    (s : TopFaces g.S g.L) :
    originalCharts g s '' (closedBall 0 1 \ ball 0 (1/4 : ℝ)) =
      actualShell χ g.R s.val (g.charts s) := by
  rw [originalCharts_image,
    image_sdiff ((g.charts s).isOpenEmbedding (g.chartData s).1).injective,
    (g.chartData s).2.1]
  rfl

theorem originalCharts_shell_subset (g : BufferedShellData χ D K B C)
    (s : TopFaces g.S g.L) :
    originalCharts g s '' (closedBall 0 1 \ ball 0 (1/4 : ℝ)) ⊆ g.carrier := by
  rw [originalCharts_shell_eq]
  intro y hy
  exact Or.inr (Set.mem_iUnion.mpr ⟨s,hy⟩)

theorem originalOpenHoles_eq_normalized (g : BufferedShellData χ D K B C)
    (d : OriginalHoleFamily g) :
    originalOpenHoles g = ⋃ s, d.charts s '' ball 0 1 :=
  iUnion_congr (originalCharts_open_hole g d)

variable [T2Space M]

theorem carrier_eq_original_open_holes (g : BufferedShellData χ D K B C)
    (d : OriginalHoleFamily g) :
    g.carrier = manifoldCarrier g.R g.S g.L g.order χ D g.n \ originalOpenHoles g := by
  simpa only [originalOpenHoles, originalCharts_image] using
    (exact_perforated_geometry g d).1

theorem carrier_disjoint_original_open_holes (g : BufferedShellData χ D K B C)
    (d : OriginalHoleFamily g) : Disjoint g.carrier (originalOpenHoles g) := by
  rw [carrier_eq_original_open_holes g d]
  exact disjoint_sdiff_left

/-- Actual open-hole coverage: the complete selected compact coordinate piece
is covered outside the original OPEN holes. This supplies the next recurrence's
coverage input, unlike merely deleting the closed holes. -/
theorem original_open_hole_coverage (g : BufferedShellData χ D K B C)
    (d : OriginalHoleFamily g) :
    (χ '' C) \ originalOpenHoles g ⊆ g.carrier := by
  rw [carrier_eq_original_open_holes g d]
  exact sdiff_subset_sdiff_left
    (final_manifoldCarrier_covers g.R g.S g.L g.order χ D g.subLS g.covers)

/-- The original batch's recurrence ledger, with the original unscaled charts
and radius one quarter. Every fact is supplied from the actual producer data. -/
theorem original_batch_recurrence_data (g : BufferedShellData χ D K B C)
    (d : OriginalHoleFamily g) :
    (TopFaces g.S g.L).Finite ∧ IsClosed g.carrier ∧
    (0 : ℝ) < 1/4 ∧ (1/4 : ℝ) < 1/2 ∧
    (∀ s, closedBall 0 1 ⊆ (originalCharts g s).source) ∧
    (∀ s, originalCharts g s '' closedBall 0 1 = χ '' cell g.R s.val) ∧
    (∀ s, originalCharts g s '' ball 0 (1/4 : ℝ) = d.charts s '' ball 0 1) ∧
    (∀ s, originalCharts g s '' closedBall 0 (1/4 : ℝ) = d.charts s '' closedBall 0 1) ∧
    (∀ s, originalCharts g s '' closedBall 0 (1/2 : ℝ) = d.charts s '' closedBall 0 2) ∧
    (∀ s, originalCharts g s '' (closedBall 0 1 \ ball 0 (1/4 : ℝ)) ⊆ g.carrier) ∧
    Disjoint g.carrier (originalOpenHoles g) ∧ D ⊆ g.carrier ∧
    (χ '' C) \ originalOpenHoles g ⊆ g.carrier := by
  exact ⟨d.finiteFaces, g.closed, by norm_num, by norm_num,
    originalCharts_source_unit g, originalCharts_unit_image g,
    originalCharts_open_hole g d, originalCharts_closed_hole g d,
    originalCharts_doubled_hole g d, originalCharts_shell_subset g,
    carrier_disjoint_original_open_holes g d, (exact_perforated_geometry g d).2.1,
    original_open_hole_coverage g d⟩

#print axioms originalCharts
#print axioms originalOpenHoles
#print axioms originalCharts_apply
#print axioms originalCharts_image
#print axioms originalCharts_source_unit
#print axioms originalCharts_unit_image
#print axioms originalCharts_closed_hole
#print axioms originalCharts_doubled_hole
#print axioms originalCharts_open_hole
#print axioms originalCharts_shell_eq
#print axioms originalCharts_shell_subset
#print axioms originalOpenHoles_eq_normalized
#print axioms carrier_eq_original_open_holes
#print axioms carrier_disjoint_original_open_holes
#print axioms original_open_hole_coverage
#print axioms original_batch_recurrence_data
end LashofOriginalBatchRecurrenceData
