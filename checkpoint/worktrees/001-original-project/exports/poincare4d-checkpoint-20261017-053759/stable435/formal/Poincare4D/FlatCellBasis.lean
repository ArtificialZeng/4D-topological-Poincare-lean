import Poincare4D.CellNeighborhoodBasis
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# From collared flat cell neighborhoods to the cell-basis input

The flat-neighborhood condition below explicitly retains an embedding of the
whole Euclidean space, so the unit closed cell has an exterior collar.  It asks
that the unit sphere miss the obstacle.  No equivalence with a general literature
definition of tameness is asserted here.
-/

noncomputable section

namespace Poincare4D

open Set Metric Topology

/-- Every obstacle point has arbitrarily small unit closed-cell neighborhoods
whose boundary misses the obstacle, parameterized by an entire Euclidean chart.
The full chart supplies a genuine exterior collar. -/
def HasFlatCellNeighborhoods {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ p ∈ A, ∀ U : Set X, IsOpen U → p ∈ U →
    ∃ φ : EuclideanSpace ℝ (Fin 4) → X,
      IsOpenEmbedding φ ∧
      p ∈ φ '' ball 0 1 ∧
      φ '' closedBall 0 1 ⊆ U ∧
      Disjoint A (φ '' sphere 0 1)

/-- If the obstacle misses the parameterized unit sphere, its closed-cell trace
and open-cell trace agree.  This statement is purely set-theoretic. -/
theorem flatCell_trace_eq_closedBall_trace
    {X : Type*} {φ : EuclideanSpace ℝ (Fin 4) → X} {A C : Set X}
    (hCA : C ⊆ A) (hboundary : Disjoint A (φ '' sphere 0 1)) :
    C ∩ (φ '' ball 0 1) = C ∩ (φ '' closedBall 0 1) := by
  have hCS : C ∩ (φ '' sphere 0 1) = ∅ :=
    disjoint_iff_inter_eq_empty.mp (hboundary.mono_left hCA)
  rw [← ball_union_sphere, image_union, inter_union_distrib_left, hCS, union_empty]

/-- Every closed subset of an obstacle with collared flat neighborhoods has the
compact-trace open-cell basis used in the avoidance construction.  Closedness,
rather than compactness of the whole obstacle, suffices for this local result. -/
theorem hasClopenCellBasis_of_hasFlatCellNeighborhoods_of_isClosed
    {X : Type*} [TopologicalSpace X] {A C : Set X}
    (hflat : HasFlatCellNeighborhoods A) (hC : IsClosed C) (hCA : C ⊆ A) :
    HasClopenCellBasis C := by
  intro p hp U hU hpU
  obtain ⟨φ, hφ, hpφ, hφU, hboundary⟩ := hflat p (hCA hp) U hU hpU
  let E := EuclideanSpace ℝ (Fin 4)
  let u : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall 0 1
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hut : u.target = ball 0 1 := OpenPartialHomeomorph.univBall_target _ zero_lt_one
  have hurange : range (u : E → E) = ball 0 1 := by
    calc
      range (u : E → E) = u '' univ := image_univ.symm
      _ = u '' u.source := by rw [hus]
      _ = u.target := u.image_source_eq_target
      _ = ball 0 1 := hut
  let ψ : E → X := φ ∘ u
  have hψ : IsOpenEmbedding ψ := hφ.comp (u.isOpenEmbedding hus)
  have hrange : range ψ = φ '' ball 0 1 := by
    dsimp only [ψ]
    rw [range_comp, hurange]
  refine ⟨ψ, hψ, hrange ▸ hpφ, ?_, ?_⟩
  · rw [hrange]
    exact (image_mono ball_subset_closedBall).trans hφU
  · rw [hrange, flatCell_trace_eq_closedBall_trace hCA hboundary]
    exact ((isCompact_closedBall (0 : E) 1).image hφ.continuous).inter_left hC

/-- In a Hausdorff space every compact subset of an obstacle with collared flat
neighborhoods has the required open-cell basis. -/
theorem hasClopenCellBasis_of_hasFlatCellNeighborhoods_of_isCompact
    {X : Type*} [TopologicalSpace X] [T2Space X] {A C : Set X}
    (hflat : HasFlatCellNeighborhoods A) (hC : IsCompact C) (hCA : C ⊆ A) :
    HasClopenCellBasis C :=
  hasClopenCellBasis_of_hasFlatCellNeighborhoods_of_isClosed hflat hC.isClosed hCA

/-- The closed obstacle itself inherits the compact-trace open-cell basis. -/
theorem HasFlatCellNeighborhoods.hasClopenCellBasis_of_isClosed
    {X : Type*} [TopologicalSpace X] {A : Set X}
    (hflat : HasFlatCellNeighborhoods A) (hA : IsClosed A) : HasClopenCellBasis A :=
  hasClopenCellBasis_of_hasFlatCellNeighborhoods_of_isClosed hflat hA Subset.rfl

/-- The compact obstacle itself inherits the compact-trace open-cell basis. -/
theorem HasFlatCellNeighborhoods.hasClopenCellBasis_of_isCompact
    {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X}
    (hflat : HasFlatCellNeighborhoods A) (hA : IsCompact A) : HasClopenCellBasis A :=
  hasClopenCellBasis_of_hasFlatCellNeighborhoods_of_isCompact hflat hA Subset.rfl

end Poincare4D
