import Poincare4D.FlatAvoidance
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Inward refinement to genuinely disjoint flat closed cells

This file proves the inward-refinement and boundary-clearing kernel. The input
is a finite family with pairwise disjoint open-cell interiors covering a compact
set; their closed cells may meet. Actual smaller closed cells are constructed,
and a second supported avoidance clears their new boundaries while fixing the
compact set pointwise. A concrete cubical-grid source for the initial open-cell
partition is a separate remaining obligation.
-/

noncomputable section

namespace Poincare4D.FiniteFlatCellCover

open Set Metric Topology
open CellMoves FlatAvoidance

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Compact sets strictly inside a chart's open unit ball fit in a smaller
actual closed ball, with a positive coordinate collar still available. -/
theorem exists_inward_openEmbedding
    {X : Type*} [TopologicalSpace X] [T2Space X] {φ : E4 → X}
    (hφ : IsOpenEmbedding φ) {K : Set X} (hK : IsCompact K)
    (hKO : K ⊆ φ '' ball 0 1) :
    ∃ ψ : E4 → X, IsOpenEmbedding ψ ∧
      K ⊆ ψ '' ball 0 1 ∧ ψ '' closedBall 0 1 ⊆ φ '' ball 0 1 := by
  have hKφ : K ⊆ range φ := hKO.trans (image_subset_range φ _)
  have hpre : IsCompact (φ ⁻¹' K) := hφ.isInducing.isCompact_preimage' hK hKφ
  have hpreball : φ ⁻¹' K ⊆ ball (0 : E4) 1 := by
    intro v hv
    obtain ⟨w, hw, heq⟩ := hKO hv
    exact hφ.injective heq ▸ hw
  obtain ⟨r, ⟨hr, hr1⟩, hKr⟩ :=
    exists_pos_lt_subset_ball zero_lt_one hpre.isClosed hpreball
  let a : E4 ≃ₜ E4 := Homeomorph.smulOfNeZero r hr.ne'
  let ψ : E4 → X := φ ∘ a
  refine ⟨ψ, hφ.comp a.isOpenEmbedding, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, rfl⟩ := hKφ hx
    have hv : ‖v‖ < r := mem_ball_zero_iff.mp (hKr hx)
    refine ⟨r⁻¹ • v, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (inv_mul_lt_one₀ hr).mpr hv
    · change φ (r • (r⁻¹ • v)) = φ v
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  · rintro x ⟨v, hv, rfl⟩
    refine ⟨r • v, ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hv)).trans_lt hr1

/-- Finite disjoint open pieces of a compact cover have compact traces. -/
theorem isCompact_trace_of_finite_disjoint_open_cover
    {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {C : Set X} (hC : IsCompact C) (O : ι → Set X)
    (hO : ∀ i, IsOpen (O i)) (hcover : C ⊆ ⋃ i, O i)
    (hdisj : Pairwise (fun i j => Disjoint (O i) (O j))) (i : ι) :
    IsCompact (C ∩ O i) := by
  have hW : IsOpen (⋃ j, ⋃ (_ : j ≠ i), O j) :=
    isOpen_iUnion fun j => isOpen_iUnion fun _ => hO j
  have heq : C ∩ O i = C ∩ (⋃ j, ⋃ (_ : j ≠ i), O j)ᶜ := by
    ext x
    constructor
    · rintro ⟨hxC, hxO⟩
      refine ⟨hxC, ?_⟩
      rintro hxW
      obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp hxW
      exact disjoint_left.mp (hdisj hji.symm) hxO hxj
    · rintro ⟨hxC, hxW⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcover hxC)
      by_cases hji : j = i
      · exact ⟨hxC, hji ▸ hxj⟩
      · exact False.elim (hxW (mem_iUnion₂.mpr ⟨j, hji, hxj⟩))
  rw [heq]
  exact hC.inter_right hW.isClosed_compl

/-- Once a smaller cell contains the compact trace inside an open region,
its boundary can be cleared off the whole sigma-compact obstacle without
moving any point of the compact set or leaving the region. -/
theorem exists_inward_flat_cell_with_clean_boundary
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {A C O : Set X} (hA : IsSigmaCompact A) (hflat : HasFlatCellNeighborhoods A)
    (hC : IsCompact C) (hO : IsOpen O)
    {ψ : E4 → X} (hψ : IsOpenEmbedding ψ)
    (htrace : C ∩ O ⊆ ψ '' ball 0 1)
    (hψO : ψ '' closedBall 0 1 ⊆ O) :
    ∃ η : E4 → X, IsOpenEmbedding η ∧
      C ∩ O ⊆ η '' ball 0 1 ∧ η '' closedBall 0 1 ⊆ O ∧
      Disjoint A (η '' sphere 0 1) := by
  let B : Set X := ψ '' sphere 0 1
  have hBnd : IsNowhereDense B := hψ.isInducing.isNowhereDense_image
    (isClosed_sphere.isNowhereDense_iff.mpr (interior_sphere (0 : E4) one_ne_zero))
  have hBO : B ⊆ O := (image_mono sphere_subset_closedBall).trans hψO
  have hBC : Disjoint B C := by
    apply disjoint_left.mpr
    rintro x ⟨v, hv, rfl⟩ hxC
    obtain ⟨w, hw, heq⟩ := htrace ⟨hxC, hBO ⟨v, hv, rfl⟩⟩
    have hwv : w = v := hψ.injective heq
    exact (not_lt_of_ge (mem_sphere_zero_iff_norm.mp hv).ge)
      (mem_ball_zero_iff.mp (hwv ▸ hw))
  have hBsupport : B ⊆ O \ C := fun x hx => ⟨hBO hx, disjoint_left.mp hBC hx⟩
  obtain ⟨H, hHfix, hHavoid, -, -⟩ :=
    exists_small_avoidance_of_flat_sigmaCompact hA hflat hBnd
      (hO.sdiff hC.isClosed) hBsupport (show (0 : ℝ) < 1 by norm_num)
  have hHfixC : ∀ x ∈ C, H x = x := fun x hx =>
    hHfix x (fun hm => hm.2 hx)
  have hHfixO : ∀ x ∉ O, H x = x := fun x hx =>
    hHfix x (fun hm => hx hm.1)
  let η : E4 → X := H ∘ ψ
  refine ⟨η, H.isOpenEmbedding.comp hψ, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, heq⟩ := htrace hx
    refine ⟨v, hv, ?_⟩
    change H (ψ v) = x
    rw [heq, hHfixC x hx.1]
  · rintro x ⟨v, hv, rfl⟩
    exact mapsTo_region_of_fixing_complement H hHfixO (hψO ⟨v, hv, rfl⟩)
  · change Disjoint A ((H ∘ ψ) '' sphere 0 1)
    rw [image_comp]
    exact hHavoid.symm

/-- A finite disjoint open-cell partition near C refines to **actual pairwise
disjoint flat closed cells**, with boundaries avoiding the entire obstacle A.
Containment inside the original open cells preserves every prescribed size or
location constraint on those cells. The initial closed cells may touch. -/
theorem exists_disjoint_flat_cells_of_disjoint_interiors
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    {A C : Set X} (hA : IsSigmaCompact A) (hflat : HasFlatCellNeighborhoods A)
    (hC : IsCompact C) (φ : ι → E4 → X) (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hcover : C ⊆ ⋃ i, φ i '' ball 0 1)
    (hdisj : Pairwise (fun i j => Disjoint (φ i '' ball 0 1) (φ j '' ball 0 1))) :
    ∃ η : ι → E4 → X,
      (∀ i, IsOpenEmbedding (η i)) ∧
      C ⊆ ⋃ i, η i '' ball 0 1 ∧
      Pairwise (fun i j => Disjoint (η i '' closedBall 0 1) (η j '' closedBall 0 1)) ∧
      (∀ i, η i '' closedBall 0 1 ⊆ φ i '' ball 0 1) ∧
      ∀ i, Disjoint A (η i '' sphere 0 1) := by
  classical
  let O : ι → Set X := fun i => φ i '' ball 0 1
  have hOopen : ∀ i, IsOpen (O i) := fun i => (hφ i).isOpenMap _ isOpen_ball
  have hcompact (i : ι) : IsCompact (C ∩ O i) :=
    isCompact_trace_of_finite_disjoint_open_cover hC O hOopen hcover hdisj i
  choose ψ hψ hCψ hψO using fun i =>
    exists_inward_openEmbedding (hφ i) (hcompact i) inter_subset_right
  choose η hη hCη hηO hηbd using fun i =>
    exists_inward_flat_cell_with_clean_boundary hA hflat hC (hOopen i)
      (hψ i) (hCψ i) (hψO i)
  refine ⟨η, hη, ?_, ?_, hηO, hηbd⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨i, hCη i ⟨hx, hi⟩⟩
  · intro i j hij
    exact (hdisj hij).mono (hηO i) (hηO j)

end Poincare4D.FiniteFlatCellCover
