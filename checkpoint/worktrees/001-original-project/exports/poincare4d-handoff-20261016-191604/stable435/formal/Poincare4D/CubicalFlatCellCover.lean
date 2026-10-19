import Poincare4D.CubicalGrid
import Poincare4D.FiniteFlatCellCover
import DifferentialGeometry.Topology.Sphere.SphereSimplyConnected

/-!
# A concrete-grid source for finite genuinely disjoint flat-cell covers

The initial partition is constructed from the integer grid, not supplied as a
cell-decomposition hypothesis. A first avoidance moves its skeleton off the
obstacle. Compactness selects finitely many open cubes; inward refinement and
a second avoidance then give actual disjoint closed cells with clean boundaries.
This file establishes existence; quantitative mesh and prescribed-region control
remain separate obligations.
-/

noncomputable section

namespace Poincare4D.CubicalFlatCellCover

open Set Metric Topology
open DifferentialGeometry.Topology
open EuclideanCubeCharts CubicalGrid FiniteFlatCellCover FlatAvoidance

/-- An actual full Euclidean chart with nowhere-dense complement suffices for
the concrete grid construction. No disjoint-cell-cover conclusion is an input. -/
theorem exists_finite_disjoint_flat_cell_cover_of_chart
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {A C : Set X} (hA : IsSigmaCompact A) (hflat : HasFlatCellNeighborhoods A)
    (hC : IsCompact C) (hCA : C ⊆ A)
    {φ : CubeSpace4 → X} (hφ : IsOpenEmbedding φ)
    (hchart : IsNowhereDense (range φ)ᶜ) :
    ∃ n : ℕ, ∃ η : Fin n → EuclideanCubeCharts.E4 → X,
      (∀ i, IsOpenEmbedding (η i)) ∧ C ⊆ ⋃ i, η i '' ball 0 1 ∧
      Pairwise (fun i j => Disjoint (η i '' closedBall 0 1) (η j '' closedBall 0 1)) ∧
      ∀ i, Disjoint A (η i '' sphere 0 1) := by
  classical
  let B : Set X := (φ '' gridSkeleton) ∪ (range φ)ᶜ
  have hB : IsNowhereDense B :=
    (hφ.isInducing.isNowhereDense_image isNowhereDense_gridSkeleton).union hchart
  obtain ⟨H, -, hHavoid, -, -⟩ := exists_small_avoidance_of_flat_sigmaCompact
    hA hflat hB isOpen_univ (subset_univ B) (show (0 : ℝ) < 1 by norm_num)
  let θ : GridIndex → EuclideanCubeCharts.E4 → X := fun k => H ∘ φ ∘ gridChart k
  have hθ (k : GridIndex) : IsOpenEmbedding (θ k) :=
    H.isOpenEmbedding.comp (hφ.comp (gridChart k).isOpenEmbedding)
  have hθimage (k : GridIndex) : θ k '' ball 0 1 = H '' (φ '' gridOpen k) := by
    change (H ∘ (φ ∘ gridChart k)) '' ball 0 1 = _
    rw [image_comp, image_comp, gridChart_image_ball]
  have hcover : C ⊆ ⋃ k, θ k '' ball 0 1 := by
    intro x hx
    have hxA := hCA hx
    have hnot : H.symm x ∉ B := by
      intro hzB
      exact disjoint_left.mp hHavoid
        ⟨H.symm x, hzB, H.apply_symm_apply x⟩ hxA
    have hzin : H.symm x ∈ range φ := by
      by_contra hn
      exact hnot (Or.inr hn)
    obtain ⟨z, hz⟩ := hzin
    have hznot : z ∉ gridSkeleton := by
      intro hzS
      exact hnot (Or.inl ⟨z, hzS, hz⟩)
    obtain ⟨k, hzk⟩ := mem_iUnion.mp (compl_gridSkeleton_subset_iUnion_gridOpen hznot)
    refine mem_iUnion.mpr ⟨k, ?_⟩
    rw [hθimage]
    exact ⟨φ z, ⟨z, hzk, rfl⟩, by rw [hz, H.apply_symm_apply]⟩
  have hdisj : Pairwise (fun k l => Disjoint (θ k '' ball 0 1) (θ l '' ball 0 1)) := by
    intro k l hkl
    rw [hθimage, hθimage]
    exact disjoint_image_of_injective H.injective
      (disjoint_image_of_injective hφ.injective (pairwise_disjoint_gridOpen hkl))
  obtain ⟨s, hscover⟩ := hC.elim_finite_subcover
    (fun k => θ k '' ball 0 1) (fun k => (hθ k).isOpenMap _ isOpen_ball) hcover
  let θs : ↥s → EuclideanCubeCharts.E4 → X := fun i => θ i.1
  have hcovers : C ⊆ ⋃ i : ↥s, θs i '' ball 0 1 := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hscover hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  have hdisjs : Pairwise (fun i j : ↥s =>
      Disjoint (θs i '' ball 0 1) (θs j '' ball 0 1)) := by
    intro i j hij
    exact hdisj (fun h => hij (Subtype.ext h))
  obtain ⟨η, hη, hηcover, hηdisj, -, hηbd⟩ :=
    exists_disjoint_flat_cells_of_disjoint_interiors hA hflat hC θs
      (fun i => hθ i.1) hcovers hdisjs
  let e : ↥s ≃ Fin (Fintype.card ↥s) := Fintype.equivFin ↥s
  refine ⟨Fintype.card ↥s, fun i => η (e.symm i), fun i => hη _, ?_, ?_, fun i => hηbd _⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hηcover hx)
    exact mem_iUnion.mpr ⟨e i, by simpa using hi⟩
  · intro i j hij
    exact hηdisj (fun h => hij (e.symm.injective h))

/-- The concrete grid construction localizes to an actual chart containing C.
The first avoidance fixes the chart complement, and every final closed cell
remains inside that chart. Its complement need not be nowhere dense. -/
theorem exists_finite_disjoint_flat_cell_cover_inside_chart
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {A C : Set X} (hA : IsSigmaCompact A) (hflat : HasFlatCellNeighborhoods A)
    (hC : IsCompact C) (hCA : C ⊆ A)
    {φ : CubeSpace4 → X} (hφ : IsOpenEmbedding φ)
    (hCchart : C ⊆ range φ) :
    ∃ n : ℕ, ∃ η : Fin n → EuclideanCubeCharts.E4 → X,
      (∀ i, IsOpenEmbedding (η i)) ∧ C ⊆ ⋃ i, η i '' ball 0 1 ∧
      Pairwise (fun i j => Disjoint (η i '' closedBall 0 1) (η j '' closedBall 0 1)) ∧
      (∀ i, Disjoint A (η i '' sphere 0 1)) ∧
      ∀ i, η i '' closedBall 0 1 ⊆ range φ := by
  classical
  let B : Set X := φ '' gridSkeleton
  have hB : IsNowhereDense B :=
    hφ.isInducing.isNowhereDense_image isNowhereDense_gridSkeleton
  obtain ⟨H, hHfix, hHavoid, -, -⟩ := exists_small_avoidance_of_flat_sigmaCompact
    hA hflat hB hφ.isOpen_range (image_subset_range φ gridSkeleton) (show (0 : ℝ) < 1 by norm_num)
  let θ : GridIndex → EuclideanCubeCharts.E4 → X := fun k => H ∘ φ ∘ gridChart k
  have hθ (k : GridIndex) : IsOpenEmbedding (θ k) :=
    H.isOpenEmbedding.comp (hφ.comp (gridChart k).isOpenEmbedding)
  have hθimage (k : GridIndex) : θ k '' ball 0 1 = H '' (φ '' gridOpen k) := by
    change (H ∘ (φ ∘ gridChart k)) '' ball 0 1 = _
    rw [image_comp, image_comp, gridChart_image_ball]
  have hθrange (k : GridIndex) : θ k '' ball 0 1 ⊆ range φ := by
    rintro x ⟨v, -, rfl⟩
    exact CellMoves.mapsTo_region_of_fixing_complement H hHfix
      (mem_range_self (gridChart k v))
  have hcover : C ⊆ ⋃ k, θ k '' ball 0 1 := by
    intro x hx
    have hxA := hCA hx
    have hnot : H.symm x ∉ B := by
      intro hzB
      exact disjoint_left.mp hHavoid
        ⟨H.symm x, hzB, H.apply_symm_apply x⟩ hxA
    have hzin : H.symm x ∈ range φ :=
      CellMoves.mapsTo_region_of_fixing_complement H.symm
        (CellMoves.inverse_fixes_complement H hHfix) (hCchart hx)
    obtain ⟨z, hz⟩ := hzin
    have hznot : z ∉ gridSkeleton := by
      intro hzS
      exact hnot ⟨z, hzS, hz⟩
    obtain ⟨k, hzk⟩ := mem_iUnion.mp (compl_gridSkeleton_subset_iUnion_gridOpen hznot)
    refine mem_iUnion.mpr ⟨k, ?_⟩
    rw [hθimage]
    exact ⟨φ z, ⟨z, hzk, rfl⟩, by rw [hz, H.apply_symm_apply]⟩
  have hdisj : Pairwise (fun k l => Disjoint (θ k '' ball 0 1) (θ l '' ball 0 1)) := by
    intro k l hkl
    rw [hθimage, hθimage]
    exact disjoint_image_of_injective H.injective
      (disjoint_image_of_injective hφ.injective (pairwise_disjoint_gridOpen hkl))
  obtain ⟨s, hscover⟩ := hC.elim_finite_subcover
    (fun k => θ k '' ball 0 1) (fun k => (hθ k).isOpenMap _ isOpen_ball) hcover
  let θs : ↥s → EuclideanCubeCharts.E4 → X := fun i => θ i.1
  have hcovers : C ⊆ ⋃ i : ↥s, θs i '' ball 0 1 := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hscover hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  have hdisjs : Pairwise (fun i j : ↥s =>
      Disjoint (θs i '' ball 0 1) (θs j '' ball 0 1)) := by
    intro i j hij
    exact hdisj (fun h => hij (Subtype.ext h))
  obtain ⟨η, hη, hηcover, hηdisj, hηsmall, hηbd⟩ :=
    exists_disjoint_flat_cells_of_disjoint_interiors hA hflat hC θs
      (fun i => hθ i.1) hcovers hdisjs
  let e : ↥s ≃ Fin (Fintype.card ↥s) := Fintype.equivFin ↥s
  refine ⟨Fintype.card ↥s, fun i => η (e.symm i), fun i => hη _, ?_, ?_, (fun i => hηbd _), ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hηcover hx)
    exact mem_iUnion.mpr ⟨e i, by simpa using hi⟩
  · intro i j hij
    exact hηdisj (fun h => hij (e.symm.injective h))
  · intro i
    exact (hηsmall (e.symm i)).trans (hθrange (e.symm i).1)

abbrev S4 := sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

/-- A point of the standard four-sphere is nowhere dense, proved through an
actual punctured-sphere chart at a different point. -/
theorem isNowhereDense_singleton_sphere4 (q : S4) : IsNowhereDense ({q} : Set S4) := by
  let p : S4 := ⟨-(q : EuclideanSpace ℝ (Fin 5)), by
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact norm_eq_of_mem_sphere q⟩
  have hqp : q ≠ p := by
    intro h
    have heq : (q : EuclideanSpace ℝ (Fin 5)) = -(q : EuclideanSpace ℝ (Fin 5)) :=
      congrArg Subtype.val h
    have hz : (2 : ℝ) • (q : EuclideanSpace ℝ (Fin 5)) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp heq
    have hzero := (smul_eq_zero.mp hz).resolve_left (by norm_num : (2 : ℝ) ≠ 0)
    exact ne_zero_of_mem_unit_sphere q hzero
  let e := sphereComplSingletonHomeomorph p
  let j : EuclideanCubeCharts.E4 → S4 := Subtype.val ∘ e.symm
  have hj : IsOpenEmbedding j :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  have hqmem : q ∈ range j := by
    change q ∈ range (Subtype.val ∘ e.symm)
    rw [range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
    exact hqp
  obtain ⟨v, hv⟩ := hqmem
  have hND : IsNowhereDense ({v} : Set EuclideanCubeCharts.E4) :=
    isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton v)
  simpa only [image_singleton, hv] using hj.isInducing.isNowhereDense_image hND

/-- The standard four-sphere has an actual global Euclidean cube chart with
nowhere-dense complementary puncture. -/
theorem exists_cube_chart_sphere4 (q : S4) :
    ∃ φ : CubeSpace4 → S4, IsOpenEmbedding φ ∧ IsNowhereDense (range φ)ᶜ := by
  let e := sphereComplSingletonHomeomorph q
  let L : EuclideanCubeCharts.E4 ≃L[ℝ] CubeSpace4 := EuclideanSpace.equiv (Fin 4) ℝ
  let φ : CubeSpace4 → S4 := (Subtype.val ∘ e.symm) ∘ L.symm
  have hφ : IsOpenEmbedding φ :=
    (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding).comp
      L.symm.toHomeomorph.isOpenEmbedding
  have hrange : range φ = {q}ᶜ := by
    dsimp only [φ]
    rw [range_comp, L.symm.surjective.range_eq, image_univ,
      range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  refine ⟨φ, hφ, ?_⟩
  rw [hrange, compl_compl]
  exact isNowhereDense_singleton_sphere4 q

/-- An actual finite pairwise-disjoint flat closed-cell cover of a compact
subset of the sigma-compact flat obstacle in the standard four-sphere.
Quantitative diameter and prescribed-neighborhood control are not claimed here. -/
theorem exists_finite_disjoint_flat_cell_cover_sphere4
    {A C : Set S4} (hA : IsSigmaCompact A) (hflat : HasFlatCellNeighborhoods A)
    (hC : IsCompact C) (hCA : C ⊆ A) (q : S4) :
    ∃ n : ℕ, ∃ η : Fin n → EuclideanCubeCharts.E4 → S4,
      (∀ i, IsOpenEmbedding (η i)) ∧ C ⊆ ⋃ i, η i '' ball 0 1 ∧
      Pairwise (fun i j => Disjoint (η i '' closedBall 0 1) (η j '' closedBall 0 1)) ∧
      ∀ i, Disjoint A (η i '' sphere 0 1) := by
  obtain ⟨φ, hφ, hchart⟩ := exists_cube_chart_sphere4 q
  exact exists_finite_disjoint_flat_cell_cover_of_chart hA hflat hC hCA hφ hchart

end Poincare4D.CubicalFlatCellCover
