import Submission.P4D.Port436
import Submission.P4D.OriginalBatchRecurrenceData
import Submission.P4D.CrossBatchHoles

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The original hole ledger after adjoining one actual generated batch.
Old charts and radii are unchanged; new charts are the unnormalized original
full-cell charts, with radius one quarter. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open LashofActualPerforatedCompactExtension LashofOriginalBatchRecurrenceData
open DS057OriginalPerforatedCarrier (TopFaces)
namespace LashofAnnularRepresentativeStageStep

variable {M ι : Type} [TopologicalSpace M]
  {χ : OpenPartialHomeomorph Euclidean4 M} {D F : Set M} {B C : Set Euclidean4}

def extendedCharts (old : ι → OpenPartialHomeomorph Euclidean4 M)
    (g : BufferedShellData χ D F B C) :
    Sum ι (TopFaces g.S g.L) → OpenPartialHomeomorph Euclidean4 M :=
  Sum.elim old (originalCharts g)

def extendedRadii (ρ : ι → ℝ) (g : BufferedShellData χ D F B C) :
    Sum ι (TopFaces g.S g.L) → ℝ := Sum.elim ρ (fun _ => 1/4)

def extendedOpenHoles (old : ι → OpenPartialHomeomorph Euclidean4 M)
    (ρ : ι → ℝ) (g : BufferedShellData χ D F B C) : Set M :=
  ⋃ i, extendedCharts old g i '' ball 0 (extendedRadii ρ g i)

theorem extendedOpenHoles_eq (old : ι → OpenPartialHomeomorph Euclidean4 M)
    (ρ : ι → ℝ) (g : BufferedShellData χ D F B C) :
    extendedOpenHoles old ρ g =
      (⋃ i, old i '' ball 0 (ρ i)) ∪ originalOpenHoles g := by
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hx⟩
    cases i with
    | inl i => exact Or.inl (mem_iUnion.mpr ⟨i, hx⟩)
    | inr s => exact Or.inr (mem_iUnion.mpr ⟨s, hx⟩)
  · rintro (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨Sum.inl i, hi⟩
    · obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨Sum.inr s, hs⟩

theorem extended_source_one (old : ι → OpenPartialHomeomorph Euclidean4 M)
    (g : BufferedShellData χ D F B C)
    (hsrc : ∀ i, closedBall 0 1 ⊆ (old i).source) :
    ∀ i, closedBall 0 1 ⊆ (extendedCharts old g i).source := by
  intro i
  cases i with
  | inl i => exact hsrc i
  | inr s => exact originalCharts_source_unit g s

theorem extended_radii (ρ : ι → ℝ) (g : BufferedShellData χ D F B C)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i < 1/2) :
    ∀ i, 0 < extendedRadii ρ g i ∧ extendedRadii ρ g i < 1/2 := by
  intro i
  cases i with
  | inl i => exact hρ i
  | inr s => norm_num [extendedRadii]

theorem extended_shells (old : ι → OpenPartialHomeomorph Euclidean4 M)
    (ρ : ι → ℝ) (g : BufferedShellData χ D F B C)
    (hD : D ⊆ g.carrier)
    (hshell : ∀ i, old i '' (closedBall 0 1 \ ball 0 (ρ i)) ⊆ D) :
    ∀ i, extendedCharts old g i ''
      (closedBall 0 1 \ ball 0 (extendedRadii ρ g i)) ⊆ g.carrier := by
  intro i
  cases i with
  | inl i => exact (hshell i).trans hD
  | inr s => exact originalCharts_shell_subset g s

theorem extended_doubled_separated
    (old : ι → OpenPartialHomeomorph Euclidean4 M) (ρ : ι → ℝ)
    (g : BufferedShellData χ D F B C) (d : OriginalHoleFamily g)
    (hold : Pairwise fun i j => Disjoint (old i '' closedBall 0 (2 * ρ i))
      (old j '' closedBall 0 (2 * ρ j)))
    (hcross : ∀ s i, Disjoint (d.charts s '' closedBall 0 2)
      (old i '' closedBall 0 (2 * ρ i))) :
    Pairwise fun i j => Disjoint
      (extendedCharts old g i '' closedBall 0 (2 * extendedRadii ρ g i))
      (extendedCharts old g j '' closedBall 0 (2 * extendedRadii ρ g j)) := by
  have hnew (s : TopFaces g.S g.L) :
      extendedCharts old g (Sum.inr s) ''
        closedBall 0 (2 * extendedRadii ρ g (Sum.inr s)) =
          d.charts s '' closedBall 0 2 := by
    norm_num only [extendedCharts, extendedRadii, Sum.elim_inr, mul_one_div]
    exact originalCharts_doubled_hole g d s
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j => exact hold (fun h => hij (congrArg Sum.inl h))
    | inr s => rw [hnew]; exact (hcross s i).symm
  | inr s =>
    cases j with
    | inl i => rw [hnew]; exact hcross s i
    | inr t =>
      rw [hnew, hnew]
      exact d.separated2 (fun h => hij (congrArg Sum.inr h))

theorem old_open_subset_extended (old : ι → OpenPartialHomeomorph Euclidean4 M)
    (ρ : ι → ℝ) (g : BufferedShellData χ D F B C) :
    (⋃ i, old i '' ball 0 (ρ i)) ⊆ extendedOpenHoles old ρ g := by
  rw [extendedOpenHoles_eq]
  exact subset_union_left

/-- Any previously covered set remains covered after appending this batch. -/
theorem previous_coverage_retained
    (old : ι → OpenPartialHomeomorph Euclidean4 M) (ρ : ι → ℝ)
    (g : BufferedShellData χ D F B C) (hD : D ⊆ g.carrier)
    (T : Set M) (hT : T \ (⋃ i, old i '' ball 0 (ρ i)) ⊆ D) :
    T \ extendedOpenHoles old ρ g ⊆ g.carrier := by
  rintro x ⟨hx, hn⟩
  exact hD (hT ⟨hx, fun h => hn (old_open_subset_extended old ρ g h)⟩)

variable [T2Space M]

/-- Geometry of one actual recursive step. These are output fields, all derived
from the same generated batch; in particular there is no stage-existence input. -/
structure StageGeometry (K : CompactExhaustion M) (n : ℕ)
    (old : ι → OpenPartialHomeomorph Euclidean4 M) (ρ : ι → ℝ)
    (C₀ : Set Euclidean4) (g : BufferedShellData χ D F B C) : Prop where
  finite : Finite (Sum ι (TopFaces g.S g.L))
  closed : IsClosed g.carrier
  old_subset : D ⊆ g.carrier
  source_one : ∀ i, closedBall 0 1 ⊆ (extendedCharts old g i).source
  radii : ∀ i, 0 < extendedRadii ρ g i ∧ extendedRadii ρ g i < 1/2
  shells : ∀ i, extendedCharts old g i ''
    (closedBall 0 1 \ ball 0 (extendedRadii ρ g i)) ⊆ g.carrier
  separated : Pairwise fun i j => Disjoint
    (extendedCharts old g i '' closedBall 0 (2 * extendedRadii ρ g i))
    (extendedCharts old g j '' closedBall 0 (2 * extendedRadii ρ g j))
  open_union : extendedOpenHoles old ρ g =
    (⋃ i, old i '' ball 0 (ρ i)) ∪ originalOpenHoles g
  old_open_subset : (⋃ i, old i '' ball 0 (ρ i)) ⊆ extendedOpenHoles old ρ g
  core_coverage : K (n+1) \ extendedOpenHoles old ρ g ⊆ g.carrier
  piece_coverage : (χ '' C₀) \ extendedOpenHoles old ρ g ⊆ g.carrier
  new_doubled_placement : ∀ s : TopFaces g.S g.L,
    originalCharts g s '' closedBall 0 (1/2 : ℝ) ⊆
      interior (K (n+3)) \ (K n ∪ ⋃ i, old i '' closedBall 0 (2 * ρ i))

theorem stage_geometry [Finite ι]
    (K : CompactExhaustion M) (n : ℕ)
    (old : ι → OpenPartialHomeomorph Euclidean4 M) (ρ : ι → ℝ)
    (C₀ : Set Euclidean4) (g : BufferedShellData χ D F B C)
    (d : OriginalHoleFamily g)
    (hsrc : ∀ i, closedBall 0 1 ⊆ (old i).source)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i < 1/2)
    (hsep : Pairwise fun i j => Disjoint (old i '' closedBall 0 (2 * ρ i))
      (old j '' closedBall 0 (2 * ρ j)))
    (hcore : K (n+1) \ (⋃ i, old i '' ball 0 (ρ i)) ⊆ D)
    (hshell : ∀ i, old i '' (closedBall 0 1 \ ball 0 (ρ i)) ⊆ D)
    (hdiscard : (χ '' C₀) \ (⋃ i, old i '' ball 0 (ρ i)) ⊆ D ∪ χ '' C)
    (hplace : ∀ s, d.charts s '' closedBall 0 2 ⊆
      interior (K (n+3)) \ (K n ∪ ⋃ i, old i '' closedBall 0 (2 * ρ i)))
    (hcross : ∀ s i, Disjoint (d.charts s '' closedBall 0 2)
      (old i '' closedBall 0 (2 * ρ i))) :
    StageGeometry K n old ρ C₀ g := by
  have hD : D ⊆ g.carrier := (exact_perforated_geometry g d).2.1
  let : Finite (TopFaces g.S g.L) := d.finiteFaces.to_subtype
  refine ⟨inferInstance, g.closed, hD, extended_source_one old g hsrc,
    extended_radii ρ g hρ, extended_shells old ρ g hD hshell,
    extended_doubled_separated old ρ g d hsep hcross,
    extendedOpenHoles_eq old ρ g, old_open_subset_extended old ρ g,
    previous_coverage_retained old ρ g hD (K (n+1)) hcore, ?_, ?_⟩
  · rintro x ⟨hx, hn⟩
    have hnold : x ∉ ⋃ i, old i '' ball 0 (ρ i) :=
      fun h => hn (old_open_subset_extended old ρ g h)
    rcases hdiscard ⟨hx, hnold⟩ with hxD | hxC
    · exact hD hxD
    · apply original_open_hole_coverage g d
      refine ⟨hxC, fun h => hn ?_⟩
      rw [extendedOpenHoles_eq]
      exact Or.inr h
  · intro s
    rw [originalCharts_doubled_hole g d s]
    exact hplace s

end LashofAnnularRepresentativeStageStep
